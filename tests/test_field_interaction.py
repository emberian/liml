"""Atomic paired admissions, including a worker success followed by a store failure."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest
from unittest.mock import patch

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples import cargo_handoff as cargo, field_handoff as field
from runtime import json_words
from runtime.field_interaction import FieldInteraction
from runtime.interaction_net import InteractionNet
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


class FieldInteractionTest(unittest.TestCase):
    def test_second_receiver_can_resend_its_paid_lot_and_running_callback(self):
        with ExitStack() as stack:
            directory = Path(stack.enter_context(TemporaryDirectory()))
            yard = directory / "yard"
            cargo.capture(yard, "cold")
            routing = stack.enter_context(CheckedRouting())
            runtime = stack.enter_context(CheckedResidentMachine())
            opts = dict(admission=routing, machine=runtime.exchange, permit=lambda route: True)
            rows = cargo.receiving_rows()
            lot = [17, 10, cargo.NEW_LOT]
            receipt = [10, cargo.CUSTODY, cargo.RECEIPT_WITNESS]
            facts = [*cargo.flight_facts(), receipt]
            with closing(Store(directory / "station", 3, NativeKernel())) as station:
                station.turn(dict(op="growth-cut", facts=[*facts, lot], version=0))
                pair = FieldInteraction(station, **opts)
                pair.install(70, (yard / cargo.PARCEL).read_bytes(), authorize=cargo.authorizes_cargo, allowed=rows)
                opened = pair.poll(70, allowed=rows)
                paid = cargo.answer(pair, 70, opened, cargo.NEW_LOT, rows)
                self.assertEqual((paid["address"], paid["pc"]), (["ground", 10, cargo.CUSTODY], 3))
                with self.assertRaises(Refused):
                    pair.capture(70, 170, allowed=[])
                forwarded = pair.capture(70, 170, allowed=rows)
            # A third vat opens only the new bytes. It rechecks an earlier
            # field the previous station had already paid and journaled.
            with closing(Store(directory / "port", 4, NativeKernel())) as port:
                port.turn(dict(op="growth-cut", facts=facts, version=0))
                pair = FieldInteraction(port, **opts)
                def authorize(image, resident):
                    return (image["world"], image["branch"], image["root"], image["revision"]) == (3, 70, 170, 2)
                installed = pair.install(80, forwarded, authorize=authorize, allowed=rows)
                self.assertEqual(installed["decision"]["missing_facts"], [lot])
                cargo.change(port, add=[lot])
                open_again = pair.poll(80, allowed=rows)
                self.assertEqual(open_again["field_ticket"], paid["field_ticket"])
                self.assertNotEqual(open_again["resident_ticket"], paid["resident_ticket"])
                stale = cargo.answer(pair, 80, paid, cargo.RECEIPT_WITNESS, rows)
                self.assertEqual(stale["status"], "stale-resident")
                finished = cargo.answer(pair, 80, open_again, cargo.RECEIPT_WITNESS, rows)
                self.assertEqual((finished["received_fields"], finished["resident_ticket"][0]),
                                 ([10, cargo.NEW_LOT, cargo.RECEIPT_WITNESS], 210))

    def test_double_ticket_and_atomic_receipt(self):
        with ExitStack() as stack:
            directory = Path(stack.enter_context(TemporaryDirectory()))
            field.capture(directory)
            gate = stack.enter_context(CheckedRouting())
            machine = stack.enter_context(CheckedResidentMachine())
            permit = [True]
            opts = dict(machine=machine.exchange, admission=gate, permit=lambda route: permit[0])
            kernel = NativeKernel()
            sender = stack.enter_context(closing(Store(directory / "1.sqlite", 1, kernel)))
            receiver = stack.enter_context(closing(Store(directory / "3.sqlite", 3, kernel)))
            graph = InteractionNet(lambda route: True, machine=machine.exchange, admission=gate)
            graph.mount("sign", [[1, "event", [[13, 1, 1]]], [2, "event", []]])
            parcel = FieldInteraction(sender, **opts).capture(field.FIELDS, field.FIELDS_ROOT,
                                                            graph.capture_resident("sign"))
            cut = sender.turn({"op": "growth-cut"})
            have = [row for row in cut["facts"] if row != field.WITNESS]
            receiver.turn({"op": "growth-cut", "version": 0, "facts": have})
            binding = FieldInteraction(receiver, **opts)
            allow = lambda image, resident: (image["world"], image["root"]) == (1, field.FIELDS_ROOT)
            with self.assertRaises(Refused):
                binding.install(101, parcel, authorize=lambda *_: False, allowed=[])
            binding.install(101, parcel, authorize=allow, allowed=[])
            open_field = binding.poll(101, allowed=[])
            self.assertEqual(open_field["address"], ["ground", *field.WITNESS[:2]])
            request = dict(field_ticket=open_field["field_ticket"], resident_ticket=open_field["resident_ticket"],
                           tag=13, value=field.WITNESS[-1])
            stale = [*request["field_ticket"][:-1], request["field_ticket"][-1] + 1]
            self.assertEqual(binding.submit(101, **dict(request, field_ticket=stale), allowed=[])["status"],
                             "stale-field")
            self.assertEqual(binding.submit(101, **dict(request, resident_ticket=request["resident_ticket"][:-1]),
                                            allowed=[])["status"], "stale-resident")
            rejected = binding.submit(101, **dict(request, tag=14), allowed=[])
            self.assertEqual((rejected["status"], rejected["resident_answer"]), ("resident-refused", []))
            permit[0] = False
            self.assertEqual(binding.submit(101, **request, allowed=[])["status"], "not-permitted")
            permit[0] = True
            held = binding.submit(101, **request, allowed=[])
            self.assertEqual((held["status"], held["missing_facts"], held["field_answer"][:2],
                              held["resident_answer"][:2], held["pc"]),
                             ("missing-facts", [field.WITNESS], [6, 1], [1, 1], 0))
            self.assertEqual(binding.poll(101, allowed=[])["field_ticket"], request["field_ticket"])
            with self.assertRaisesRegex(ValueError, "addressed resident"):
                receiver.turn(dict(op="supply-field", branch=101, revision=1, value=field.WITNESS[-1]))
            receiver.turn(dict(op="growth-cut", version=1, facts=[*have, field.WITNESS]))
            journal = receiver.event
            def fail_commit(branch, **row):
                if row["op"] == "field-resident-step":
                    raise OSError("stopped after staging both successors")
                return journal(branch, **row)
            with patch.object(receiver, "event", side_effect=fail_commit), self.assertRaises(OSError):
                binding.submit(101, **request, allowed=[])
            self.assertEqual((binding.poll(101, allowed=[])["revision"], receiver.state("101")["completed"]),
                             (1, None))

            admitted = [[0, [1, 1, 1, 13, 1, 13, 1, field.WITNESS[-1]]]]
            barrier = Barrier(2)
            def receive():
                with (closing(Store(directory / "3.sqlite", 3, NativeKernel())) as other,
                      CheckedRouting() as routing, CheckedResidentMachine() as resident):
                    independent = FieldInteraction(other, admission=routing, machine=resident.exchange,
                                                   permit=lambda route: True)
                    barrier.wait(timeout=20)
                    return independent.submit(101, **request, allowed=admitted)
            with ThreadPoolExecutor(2) as pool:
                deliveries = [pool.submit(receive) for _ in range(2)]
                first, second = [job.result(timeout=40) for job in deliveries]
            self.assertNotEqual(first["duplicate"], second["duplicate"])
            done, repeated = sorted([first, second], key=lambda reply: reply["duplicate"])
            self.assertEqual(repeated, dict(done, duplicate=True))
            self.assertEqual((done["status"], done["value"], done["pc"], done["field_answer"][0]),
                             ("returned", field.WITNESS[-1], 1, 9))
            replay = binding.submit(101, **request, allowed=admitted)
            self.assertEqual(replay, dict(done, duplicate=True))
            before = receiver.turn(dict(op="inspect", branch=101))["events"]
            self.assertEqual([e["op"] for e in before].count("field-resident-step"), 1)
            self.assertEqual([e["op"] for e in before].count("fields-return"), 1)
            self.assertTrue(binding.install(101, parcel, authorize=allow, allowed=[])["duplicate"])
            self.assertEqual(binding.poll(101, allowed=admitted)["status"], "returned")
            tampered = json_words.loads(parcel)
            tampered["resident"].append(0)
            with self.assertRaises(Refused):
                binding.install(102, json_words.dumps(tampered).encode(), authorize=allow, allowed=[])


if __name__ == "__main__":
    unittest.main()
