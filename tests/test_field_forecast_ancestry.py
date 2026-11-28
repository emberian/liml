"""A forecast's experiment follows a field, while each custodian admits its own proof."""
from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import framed_future
from examples.capsule_handoff import members
from examples.field_regraft_vats import replace_facts
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


SOURCE, PEER = framed_future.SENDER, framed_future.RECEIVER
DONOR = 3
SLOTS = [{"var": 0}]
RESULT = {"result": {"type": "Nat", "value": 47}}


def publish(mesh, root, event, certificate):
    mesh.invoke(DONOR, {"op": "publish-field-forecast", "root": root, "event": event,
                        "arity": 1, "slots": SLOTS, "certificate": certificate})


def guard(mesh, world, branch, revision, root, event):
    return mesh.invoke(world, {"op": "guard-field-forecast", "branch": branch, "revision": revision,
                               "provider": {"world": DONOR, "root": root},
                               "arity": 1, "slots": SLOTS, "event": event})


def supply(mesh, world, branch, revision, value):
    return mesh.invoke(world, {"op": "supply-field", "branch": branch, "revision": revision, "value": value})


def state(mesh, world, branch):
    return mesh.invoke(world, {"op": "inspect", "branch": branch})


class ForecastAncestry(unittest.TestCase):
    def test_guard_forks_but_admission_depends_on_the_custodian_and_the_flight(self):
        # Fixture publications 92 and 93 seal the same sensor reading under
        # clocks 5 and 6. Clock 5 adds the next choice; clock 6 ignores it.
        parent, clock5, old_root, guarded_root = 33, 22, 93, 120
        fork, regraft = 60, 61
        donor_root = 121
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            framed_future.capture(path)
            with Mesh(members(path, (SOURCE, PEER, DONOR))) as mesh:
                publish(mesh, donor_root, RESULT, framed_future.UNIFORM)
                registered = guard(mesh, SOURCE, parent, 1, donor_root, RESULT)
                self.assertEqual(registered["status"], "guarded")
                old_source = {"branch": parent, "revision": 1, "root": old_root}
                move = {"op": "regraft-fields", "branch": regraft, "source": old_source,
                        "conversion": clock5, "schema": framed_future.SCHEMA, "program": {"field": [0, 0]}}
                with self.assertRaises(ValueError):
                    mesh.carry_fields(SOURCE, parent, old_root, PEER, fork)
                with self.assertRaises(ValueError):
                    mesh.invoke(SOURCE, move)
                parent_call = mesh.send_field_forecast(SOURCE, parent)
                self.assertEqual(mesh.receive_field_forecast(parent_call)["status"], "forecast-admitted")
                self.assertEqual(mesh.carry_fields(SOURCE, parent, guarded_root, PEER, fork)["revision"], 1)
                waiting = supply(mesh, PEER, fork, 1, 9)
                self.assertEqual(waiting["status"], "awaiting-forecast")
                self.assertEqual(waiting["question"]["field"], registered["question"]["field"])
                fork_call = mesh.send_field_forecast(PEER, fork)
                self.assertEqual((fork_call["caller"], fork_call["branch"], fork_call["world"]),
                                 (PEER, fork, DONOR))
                self.assertNotEqual(parent_call, fork_call)
                # The donor can still answer; the receiver's own cut lacks the warrant.
                blocked = mesh.receive_field_forecast(fork_call)
                self.assertEqual(blocked["status"], "conversion-blocked")
                self.assertEqual(state(mesh, PEER, fork)["revision"], 1)
                replace_facts(mesh, PEER, grant=[framed_future.WARRANT])
                self.assertEqual(mesh.receive_field_forecast(fork_call)["status"], "forecast-admitted")
                replace_facts(mesh, PEER, revoke=[framed_future.WARRANT])
                self.assertEqual(supply(mesh, PEER, fork, 1, 9)["status"], "conversion-blocked")

                moved = mesh.invoke(SOURCE, dict(move, source=dict(old_source, root=guarded_root)))
                self.assertEqual((moved["status"], moved["received_fields"]), ("awaiting-field", [47]))
                self.assertEqual(moved["receipt"]["clock_code"], 5)
                waiting = supply(mesh, SOURCE, regraft, 1, 9)
                self.assertEqual(waiting["status"], "awaiting-forecast")
                self.assertEqual(waiting["question"]["field"], moved["archive"])
                self.assertNotEqual(waiting["question"]["field"], registered["question"]["field"])
                regraft_call = mesh.send_field_forecast(SOURCE, regraft)
                self.assertEqual(mesh.receive_field_forecast(regraft_call)["status"], "refused")
                self.assertEqual(state(mesh, SOURCE, regraft)["revision"], 1)
                self.assertEqual(supply(mesh, SOURCE, parent, 1, 9)["value"], 47)

            # This fork already received its own proof. Restoring the warrant
            # allows the actual turn with neither donor nor source online.
            with Mesh(members(path, (PEER,))) as peer:
                replace_facts(peer, PEER, grant=[framed_future.WARRANT])
                settled = supply(peer, PEER, fork, 1, 9)
                self.assertEqual((settled["status"], settled["value"], settled["revision"]), ("returned", 47, 2))

    def test_spent_forecasts_are_a_prefix_across_a_round_trip(self):
        question = {"field": "Nat"}
        uniform = {"uniform": {"seed": [0], "branches": []}}
        schema = {"return": {"type": "Nat", "term": {"var": 0}}}
        for _ in range(3):
            schema = {"read": {"type": "Nat", "then": schema}}
        first, second, third = 60, 61, 62
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            framed_future.capture(path)
            with Mesh(members(path, (SOURCE, PEER, DONOR))) as mesh:
                replace_facts(mesh, PEER, grant=[framed_future.WARRANT])
                publish(mesh, 122, question, uniform)
                mesh.invoke(SOURCE, {"op": "start-fields", "branch": first, "conversion": 23, "schema": schema})
                for world, branch, rev, value in ((SOURCE, first, 0, 8), (PEER, second, 1, 9)):
                    self.assertEqual(guard(mesh, world, branch, rev, 122, question)["status"], "guarded")
                    ticket = mesh.send_field_forecast(world, branch)
                    self.assertEqual(mesh.receive_field_forecast(ticket)["status"], "forecast-admitted")
                    self.assertEqual(supply(mesh, world, branch, rev, value)["status"], "awaiting-field")
                    if rev == 0:
                        mesh.carry_fields(SOURCE, first, 123, PEER, second)
                one = state(mesh, SOURCE, first)["forecast_receipts"]
                both = state(mesh, PEER, second)["forecast_receipts"]
                self.assertEqual(len(one), 1)
                self.assertEqual(len(both), 2)
                self.assertEqual(both[:1], one)
            # At the store's inbound boundary, try a well-formed image with
            # the first owner's spent turn omitted. The retained second receipt
            # is genuine. Only comparison to the pinned predecessor finds the loss.
            with closing(Store(path / f"{PEER}.sqlite", PEER, NativeKernel())) as exporter:
                image = exporter.turn({"op": "seal-fields", "branch": second, "root": 124})
            with closing(Store(path / f"{SOURCE}.sqlite", SOURCE, NativeKernel())) as receiver:
                incomplete = dict(image, forecast_receipts=both[1:])
                with self.assertRaises(ValueError):
                    receiver.turn({"op": "install-fields", "branch": third, "archive": incomplete})
            with Mesh(members(path, (SOURCE, PEER))) as mesh:
                mesh.carry_fields(PEER, second, 124, SOURCE, third)
                self.assertEqual(state(mesh, SOURCE, third)["forecast_receipts"], both)
                closed = supply(mesh, SOURCE, third, 2, 10)
                self.assertEqual((closed["received_fields"], closed["value"]), ([8, 9, 10], 10))


if __name__ == "__main__":
    unittest.main()
