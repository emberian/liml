"""A living screenshot's release choice is justified at its current causal cut."""

from copy import deepcopy
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.resident_query import Custodian
from examples.witness_hole import (
    ABI, BUILDER, KEY, REGISTRY, RELEASE, capture, members_at, merge_platforms, resume, start_release,
)
from runtime.mesh import Mesh


@unittest.skipUnless(configured(), "requires the real Candle prover")
class CheckedReleaseTests(unittest.TestCase):
    def test_delayed_proof_survives_restart_but_the_larger_class_needs_a_fresh_witness(self):
        with TemporaryDirectory() as directory:
            parked = Path(directory) / "parked"
            restored = Path(directory) / "restored"
            ticket = capture(parked)
            self.assertEqual({path.name for path in parked.iterdir()},
                             {"ticket.json", f"{REGISTRY}.sqlite", f"{RELEASE}.sqlite"})
            with self.assertRaisesRegex(ValueError, "fresh directory"):
                capture(parked)
            shutil.copytree(parked, restored)
            with Mesh(members_at(restored)) as mesh:
                merge_platforms(mesh, 41, [11, 12, 13])
                self.assertEqual(mesh.receive_witness(ticket)["op"], "witness-stale")
                self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))
            # Simulate losing the original resume command after its first
            # delivery. Retrying uses the archived outcome and advances once.
            report = resume(restored)
            self.assertEqual(report, dict(cut=[11, 12, 13], original=[11],
                                          requested=[11, 12], current=[11, 12, 13],
                                          late="witness-stale", previous_image=17,
                                          witness=23, installed=23, already_settled=False))
            self.assertEqual(resume(restored), dict(report, already_settled=True))
            with Mesh(members_at(parked)) as mesh:
                waiting = mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})
                self.assertEqual(waiting["witness_pending"]["question"]["slot"], ticket["slot"])
                self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))
            with Mesh(members_at(restored)) as mesh:
                state = mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})
                self.assertEqual(state["proposal"]["historical"]["members"], [11, 12, 13])
                self.assertEqual([r[3:] for r in state["rows"]], [ABI])
                target = mesh.invoke(RELEASE, {"op": "target", "key": KEY})
                self.assertEqual(target["version"], 1)
                events = [event for event in state["events"]
                          if event["op"] in ("witness-stale", "witness-filled")]
                self.assertEqual([event["witness_value"] for event in events], [17, 23])
                self.assertEqual([[row[0] for row in event["question"]["claim"]["cases"]]
                                  for event in events], [[11, 12], [11, 12, 13]])
                self.assertTrue(all(len(event["verified_event"]) == 64 for event in events))
                self.assertNotEqual(events[0]["verified_event"], events[1]["verified_event"])
                self.assertEqual([(ref["witness"], ref["event_sha256"])
                                  for ref in target["witness_citations"]],
                                 [(23, events[1]["verified_event"])])

    def test_witness_and_proof_are_both_checked_before_the_hole_fills(self):
        with TemporaryDirectory() as directory:
            members = members_at(directory)
            with Mesh(members) as mesh:
                start_release(mesh)
                merge_platforms(mesh, 40, [11, 12])
                ticket = mesh.send_witness(RELEASE, BUILDER)
                pending = mesh.invoke(RELEASE, {"op": "tick", "branch": BUILDER})["question"]
            # The trusted transport boundary lets this test damage the bytes
            # between intact custodian endpoints. Ordinary traffic uses Mesh.
            with Custodian(Path(directory) / f"{REGISTRY}.sqlite", REGISTRY) as supplier:
                real = supplier.call("answer-witness", question=pending)
            with Custodian(Path(directory) / f"{RELEASE}.sqlite", RELEASE) as receiver:
                before = receiver.call("inspect", branch=BUILDER)
                self.assertEqual(real["witness"], 17)
                # 23 fits these two platforms, too. A proof about 17 cannot
                # fill a hole with 23, even though both candidates would run.
                substituted = dict(real, witness=23)
                broken = deepcopy(real)
                broken["proof"]["event_sha256"] = "0" * 64
                for bad in (substituted, broken):
                    with self.subTest(reply="candidate" if bad is substituted else "proof"):
                        reply = receiver.send("deliver-witness", branch=BUILDER, reply=bad)
                        self.assertFalse(reply["ok"])
                        state = receiver.call("inspect", branch=BUILDER)
                        self.assertEqual(state["pc"], before["pc"])
                        self.assertIsNone(receiver.call("target", key=KEY))
            with Mesh(members) as mesh:
                self.assertEqual(mesh.receive_witness(ticket)["witness"], 17)
                self.assertEqual(mesh.advance(RELEASE, BUILDER)["target"]["value"], 17)

    def test_refoliating_an_already_filled_binder_rechecks_its_next_use(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            start_release(mesh)
            merge_platforms(mesh, 40, [11, 12])
            first = mesh.advance(RELEASE, BUILDER)
            self.assertEqual((first["op"], first["witness"]), ("witness-filled", 17))
            old_pc = mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})["pc"]
            merge_platforms(mesh, 41, [11, 12, 13])
            replacement = mesh.advance(RELEASE, BUILDER)
            self.assertEqual((replacement["op"], replacement["witness"]), ("witness-filled", 23))
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))
            self.assertEqual(mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})["pc"], old_pc)
            self.assertEqual(mesh.advance(RELEASE, BUILDER)["target"]["value"], 23)


if __name__ == "__main__":
    unittest.main()
