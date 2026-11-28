"""Scoped sessions keep their receipts across durable custody and authority changes."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_handoff import OPEN, source
from runtime import scoped_checkpoint
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


def except_grant(grant):
    return {"default": True, "exceptions": [grant]}


def step(mesh, world, branch, result):
    return mesh.invoke(world, {"op": "step-scoped", "branch": branch, "ticket": result["ticket"]})


def authority(mesh, world, branch, result, *, replay=OPEN, live=OPEN):
    return mesh.invoke(world, {"op": "set-scoped-authority", "branch": branch, "ticket": result["ticket"],
                               "replay_policy": replay, "live_policy": live})


class ScopedStoreHandoff(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.members = {world: local_member(world, Path(directory.name) / f"{world}.sqlite") for world in (17, 29)}
        self.mesh = Mesh(self.members)
        self.addCleanup(self.mesh.close)
        self.start = self.mesh.invoke(17, {"op": "start-scoped", "branch": 1, "source": source(),
                                          "replay_policy": OPEN, "live_policy": OPEN})
        self.outer = step(self.mesh, 17, 1, self.start)
        self.nested = step(self.mesh, 17, 1, self.outer)
        self.assertEqual(self.nested["pending"], [self.outer["event"], self.nested["event"]])

    def carry(self, child, root=71, replay=OPEN, live=OPEN):
        return self.mesh.carry_scoped(17, 1, root, 29, child, replay_policy=replay, live_policy=live)

    def test_recipient_replays_the_past_then_pays_for_each_live_ancestor(self):
        child = self.carry(8)
        self.assertEqual(child["pending"], self.nested["pending"])
        self.assertEqual(child["ticket"]["image"], self.nested["ticket"]["image"])
        self.assertEqual(child["ticket"]["origin"], {"world": 17, "branch": 1, "root": 71})

        reference = step(self.mesh, 17, 1, self.nested)
        calls = [grant for grant in reference["grants"] if grant[0] == "call"]
        self.assertEqual([(g[1], g[2]) for g in calls], [([44, 0], [22, 0]), ([22, 0], [33, 0])])
        for revoked in calls:
            with self.subTest(sender=revoked[1], receiver=revoked[2]):
                child = authority(self.mesh, 29, 8, child, live=except_grant(revoked))
                checked = self.mesh.invoke(29, {"op": "reopen-scoped", "branch": 8})
                self.assertEqual(checked, child)
                with self.assertRaisesRegex(ValueError, "scoped grant refused"):
                    step(self.mesh, 29, 8, child)
                self.assertEqual(self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 8}), child)

        child = authority(self.mesh, 29, 8, child)
        self.mesh.close()
        # The original vat is absent from this router. All remaining execution uses the imported image.
        with Mesh({29: self.members[29]}) as standalone:
            child = standalone.invoke(29, {"op": "reopen-scoped", "branch": 8})
            child = step(standalone, 29, 8, child)
            for field in ("status", "event", "pending", "grants", "transits"):
                self.assertEqual(child[field], reference[field], field)
            receipt = child["event"]
            self.assertEqual((child["status"], receipt["row"][-2:]), ("answered", [7, 8]))
            plan = step(standalone, 29, 8, child)
            self.assertEqual(plan["event"]["children"], [receipt])
            self.assertEqual(plan["event"]["row"][-2:], [7, 15])
            survey = step(standalone, 29, 8, plan)
            self.assertEqual((survey["status"], survey["event"]["question"][-1]), ("asked", 15))
            final_survey = step(standalone, 29, 8, survey)
            done = step(standalone, 29, 8, final_survey)
            self.assertEqual((done["status"], done["revision"], done["event"]["value"]), ("done", 7, 16))
            self.assertEqual(done["event"]["rows"], [receipt["row"], plan["event"]["row"], final_survey["event"]["row"]])

    def test_revoking_a_recorded_call_prevents_import_or_reopening_without_erasing_the_cut(self):
        inner_call, = [g for g in self.nested["grants"] if g[:3] == ["call", [22, 0], [33, 0]]]
        denied = except_grant(inner_call)
        with self.assertRaisesRegex(ValueError, "scoped grant refused"):
            self.carry(8, replay=denied)
        with self.assertRaises(ValueError):
            self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 8})

        child = self.carry(8)
        revoked = authority(self.mesh, 29, 8, child, replay=denied)
        self.assertEqual(revoked["ticket"]["image"], child["ticket"]["image"])
        self.assertGreater(revoked["ticket"]["epoch"], child["ticket"]["epoch"])
        self.assertEqual(self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 8}), revoked)
        with self.assertRaisesRegex(ValueError, "scoped grant refused"):
            self.mesh.invoke(29, {"op": "reopen-scoped", "branch": 8})
        with self.assertRaisesRegex(ValueError, "scoped grant refused"):
            step(self.mesh, 29, 8, revoked)
        restored = authority(self.mesh, 29, 8, revoked)
        self.assertEqual(self.mesh.invoke(29, {"op": "reopen-scoped", "branch": 8}), restored)
        with self.assertRaises(ValueError):
            step(self.mesh, 29, 8, child)
        accepted = step(self.mesh, 29, 8, restored)
        self.assertEqual((accepted["status"], accepted["revision"]), ("answered", 3))

    def test_retries_follow_the_epoch_that_authorized_the_original_transition(self):
        self.assertEqual(step(self.mesh, 17, 1, self.start), dict(self.outer, duplicate=True))
        grant, = self.outer["grants"]
        restricted = authority(self.mesh, 17, 1, self.nested, live=except_grant(grant))
        with self.assertRaisesRegex(ValueError, "predates the current authority"):
            step(self.mesh, 17, 1, self.start)
        restored = authority(self.mesh, 17, 1, restricted)
        self.assertEqual(restored["ticket"]["authority"], self.nested["ticket"]["authority"])
        with self.assertRaisesRegex(ValueError, "predates the current authority"):
            step(self.mesh, 17, 1, self.start)
        self.assertEqual(restored["revision"], 2)
        self.assertEqual(step(self.mesh, 17, 1, restored)["revision"], 3)

    def test_a_sealed_cut_is_immutable_and_tickets_bind_the_installation(self):
        a = self.carry(8)
        saved = self.mesh.invoke(17, {"op": "root-info", "root": 71})
        self.assertEqual((saved["kind"], saved["archive"]["revision"]), ("scoped", 2))
        self.assertEqual(saved["archive"]["image"]["turns"][-1]["pending"], self.nested["pending"])
        self.assertEqual(self.carry(8), dict(a, duplicate=True))

        advanced = step(self.mesh, 17, 1, self.nested)
        b = self.carry(9)
        self.assertEqual(self.mesh.invoke(17, {"op": "root-info", "root": 71}), saved)
        self.assertEqual((b["revision"], b["ticket"]["image"]), (2, a["ticket"]["image"]))
        with self.assertRaises(ValueError):
            step(self.mesh, 29, 8, b)
        with self.assertRaises(ValueError):
            self.carry(8, root=72)
        with self.assertRaises(ValueError):
            self.carry(8, live=except_grant(self.start["grants"][0]))
        self.assertEqual(self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 8}), a)
        newest = self.carry(10, root=72)
        self.assertEqual((newest["revision"], newest["ticket"]["image"]), (3, advanced["ticket"]["image"]))

        continued = step(self.mesh, 29, 8, a)
        back = self.mesh.carry_scoped(29, 8, 53, 17, 11, replay_policy=OPEN, live_policy=OPEN)
        self.assertEqual(back["event"], advanced["event"])
        self.assertEqual(back["ticket"]["image"], continued["ticket"]["image"])
        self.assertEqual(self.mesh.invoke(29, {"op": "root-info", "root": 53})["archive"]["parent"],
                         {"world": 17, "branch": 1, "root": 71})


class ScopedWriterRace(unittest.TestCase):
    def start_constant(self, mesh, world, branch):
        program = {"inputs": {}, "operations": {}, "result": "Nat", "body": {"return": 47}}
        source = {"setup": [], "client": {"at": [world, branch], "values": {}, "links": {}, "program": program}}
        return mesh.invoke(world, {"op": "start-scoped", "branch": branch, "source": source,
                                   "replay_policy": OPEN, "live_policy": OPEN})

    def concurrent_requests(self, world, *calls):
        barrier = Barrier(len(calls))

        def send(mesh, request):
            barrier.wait(timeout=10)
            try:
                return mesh.invoke(world, request)
            except ValueError as error:
                return error

        with ThreadPoolExecutor(max_workers=len(calls)) as callers:
            concurrent = [callers.submit(send, mesh, command) for mesh, command in calls]
            return [task.result(timeout=30) for task in concurrent]

    def test_two_custodians_publish_one_return_and_replay_the_same_receipt(self):
        world, branch = 31, 9
        inspect = {"op": "inspect-scoped", "branch": branch}
        with TemporaryDirectory() as directory:
            members = {world: local_member(world, Path(directory) / "lexical.db")}
            with Mesh(members) as first, Mesh(members) as second:
                before = self.start_constant(first, world, branch)
                # Warm each independent child and confirm it sees the same durable ticket.
                self.assertEqual(second.invoke(world, inspect), before)
                submit = {"op": "step-scoped", "branch": branch, "ticket": before["ticket"]}
                outcomes = self.concurrent_requests(world, (first, submit), (second, submit))
                for outcome in outcomes:
                    self.assertIsInstance(outcome, dict)
                self.assertCountEqual([outcome["duplicate"] for outcome in outcomes], [False, True])
                original, retry = sorted(outcomes, key=lambda outcome: outcome["duplicate"])
                self.assertEqual(retry, dict(original, duplicate=True))
                self.assertEqual((original["status"], original["revision"]), ("done", 1))

            # A newly opened process must find the original publication in SQLite.
            with Mesh(members) as reopened:
                self.assertEqual(reopened.invoke(world, submit), retry)
                after = reopened.invoke(world, inspect)
                self.assertEqual((after["status"], after["revision"]), ("done", 1))
                self.assertEqual(after["event"]["value"], 47)
                self.assertEqual(reopened.invoke(world, dict(inspect, op="reopen-scoped")), after)
                with self.assertRaisesRegex(ValueError, "returned|completed|terminal"):
                    reopened.invoke(world, dict(submit, ticket=after["ticket"]))
                self.assertEqual(reopened.invoke(world, inspect), after)
                self.assertEqual(reopened.invoke(world, submit), retry)

    def test_replacing_authority_and_stepping_compete_for_the_same_ticket(self):
        world, branch = 31, 9
        inspect = {"op": "inspect-scoped", "branch": branch}
        with TemporaryDirectory() as directory:
            members = {world: local_member(world, Path(directory) / "lexical.db")}
            with Mesh(members) as first, Mesh(members) as second:
                before = self.start_constant(first, world, branch)
                self.assertEqual(second.invoke(world, inspect), before)
                step = {"op": "step-scoped", "branch": branch, "ticket": before["ticket"]}
                restrict = dict(step, op="set-scoped-authority", replay_policy={"default": True, "exceptions": []},
                                live_policy={"default": False, "exceptions": []})
                requests = [step, restrict]
                outcomes = self.concurrent_requests(world, (first, step), (second, restrict))
                self.assertCountEqual([isinstance(out, dict) for out in outcomes], [False, True])
                winner = next(i for i, out in enumerate(outcomes) if isinstance(out, dict))
                committed, refused = outcomes[winner], outcomes[1 - winner]
                self.assertFalse(committed["duplicate"])
                self.assertRegex(str(refused), "already committed a different command")
                expected = [("done", 1, 0), ("started", 0, 1)][winner]
                self.assertEqual((committed["status"], committed["revision"], committed["ticket"]["epoch"]), expected)

            with Mesh(members) as restarted:
                self.assertEqual(restarted.invoke(world, inspect), committed)
                self.assertEqual(restarted.invoke(world, requests[winner]), dict(committed, duplicate=True))
                with self.assertRaisesRegex(ValueError, "already committed a different command"):
                    restarted.invoke(world, requests[1 - winner])
                # The losing command still works with the next ticket. Either ordering
                # converges to one published return and one authority change.
                final = restarted.invoke(world, dict(requests[1 - winner], ticket=committed["ticket"]))
                self.assertEqual((final["status"], final["revision"], final["ticket"]["epoch"]), ("done", 1, 1))
                self.assertEqual(final["event"]["value"], 47)
                self.assertEqual(restarted.invoke(world, dict(inspect, op="reopen-scoped")), final)

    def test_revocation_after_native_advance_prevents_publication(self):
        world, branch = 31, 9
        native_done, may_publish = Event(), Event()
        native_advance = scoped_checkpoint.advance

        def gate_after_advance(*args):
            result = native_advance(*args)
            self.assertEqual(result[1]["status"], "asked")
            native_done.set()
            if not may_publish.wait(20):
                raise TimeoutError("speculative worker was not released")
            return result

        with TemporaryDirectory() as directory:
            db = Path(directory) / "lexical.db"
            worker = native_worker()

            def invoke(request):
                with closing(Store(db, world, NativeKernel(worker))) as store:
                    return store.turn(request)

            before = invoke({"op": "start-scoped", "branch": branch, "source": source(),
                             "replay_policy": OPEN, "live_policy": OPEN})
            step = {"op": "step-scoped", "branch": branch, "ticket": before["ticket"]}
            revoke = dict(step, op="set-scoped-authority", replay_policy=OPEN,
                          live_policy={"default": False, "exceptions": []})
            with ThreadPoolExecutor(max_workers=2) as callers, patch.object(scoped_checkpoint, "advance", gate_after_advance):
                pending = callers.submit(invoke, step)
                try:
                    self.assertTrue(native_done.wait(10), "old authority did not permit the original native call")
                    # This writer must commit while the speculative native result is held.
                    changed = callers.submit(invoke, revoke).result(timeout=10)
                    self.assertEqual((changed["status"], changed["revision"], changed["ticket"]["epoch"]),
                                     ("started", 0, 1))
                finally:
                    may_publish.set()
                with self.assertRaisesRegex(ValueError, "different command"):
                    pending.result(timeout=10)

            inspect = {"op": "reopen-scoped", "branch": branch}
            self.assertEqual(invoke(inspect), changed)
            with self.assertRaisesRegex(ValueError, "grant refused"):
                invoke(dict(step, ticket=changed["ticket"]))
            self.assertEqual(invoke(inspect), changed)


if __name__ == "__main__":
    unittest.main()
