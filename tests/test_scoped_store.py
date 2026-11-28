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
from runtime.capsule_store import digest
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


def except_grant(grant):
    return {"default": True, "exceptions": [grant]}


def receipt_survey():
    program = source()["client"]["program"]
    survey = program["body"]["perform"]["then"]["perform"]
    survey["arg"] = {"add": [{"receipt": ["next", 0, "answer"]},
                             {"receipt": ["next", "return", "answer"]}]}
    return program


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

    def test_fork_edits_the_waiting_caller_and_keeps_the_receipts_of_both_open_calls(self):
        parent = self.carry(8)
        program = receipt_survey()
        fork = {"op": "fork-scoped-client", "branch": 8, "ticket": parent["ticket"], "child": 9,
                "program": program, "replay_policy": OPEN, "live_policy": OPEN}
        child = self.mesh.invoke(29, fork)
        self.assertEqual((child["revision"], child["pending"]), (2, parent["pending"]))
        self.assertNotEqual(child["ticket"]["image"], parent["ticket"]["image"])
        self.assertIsNone(child["ticket"]["origin"])
        self.assertEqual(self.mesh.invoke(29, fork), dict(child, duplicate=True))
        self.assertEqual(self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 8}), parent)

        # A distinct fork may select an independent future at the same parent cut.
        alternative = source()["client"]["program"]
        alternative["body"]["perform"]["then"] = {"return": {"receipt": ["next", 0, "world"]}}
        other = self.mesh.invoke(29, dict(fork, child=10, program=alternative))
        self.assertNotEqual(other["ticket"]["image"], child["ticket"]["image"])
        with self.assertRaises(ValueError):
            self.mesh.invoke(29, dict(fork, program=alternative))

        returned = self.mesh.carry_scoped(29, 9, 91, 17, 13, replay_policy=OPEN, live_policy=OPEN)
        archive = self.mesh.invoke(29, {"op": "root-info", "root": 91})["archive"]
        self.assertIsNone(archive["parent"])
        self.assertEqual(archive["lineage"], [{"ticket": parent["ticket"], "child": [29, 9],
                                               "prior_program": source()["client"]["program"],
                                               "new_program": digest(program)}])
        self.assertEqual(child["ticket"]["lineage"], digest(archive["lineage"]))
        self.assertEqual(returned["ticket"]["lineage"], child["ticket"]["lineage"])
        self.assertEqual(returned["ticket"]["origin"], {"world": 29, "branch": 9, "root": 91})
        self.assertEqual(archive["lineage"][0]["ticket"]["origin"], {"world": 17, "branch": 1, "root": 71})
        self.assertEqual(returned["pending"], parent["pending"])
        self.assertEqual(returned["ticket"]["image"], child["ticket"]["image"])
        for _ in range(2):
            parent = step(self.mesh, 29, 8, parent)
            returned = step(self.mesh, 17, 13, returned)
            other = step(self.mesh, 29, 10, other)
            for result in (returned, other):
                self.assertEqual(result["event"], parent["event"])
                self.assertEqual(result["transits"], parent["transits"])

        # Nested handler measured 8; its parent returned 15. The edited caller
        # uses both recorded values, and the independent sibling reads the author.
        self.assertEqual(parent["event"]["children"][0]["row"][-1], 8)
        self.assertEqual(parent["event"]["row"][-1], 15)
        parent = step(self.mesh, 29, 8, parent)
        returned = step(self.mesh, 17, 13, returned)
        other = step(self.mesh, 29, 10, other)
        self.assertEqual((other["status"], other["event"]["value"]), ("done", 33))
        self.assertEqual(parent["event"]["question"][-1], 15)
        self.assertEqual(returned["event"]["question"][-1], 23)
        for _ in range(2):
            parent = step(self.mesh, 29, 8, parent)
            returned = step(self.mesh, 17, 13, returned)
        self.assertEqual((parent["event"]["value"], returned["event"]["value"]), (16, 24))

    def test_second_edit_after_one_native_return_keeps_both_authors_and_their_cuts(self):
        first = self.mesh.invoke(17, {"op": "fork-scoped-client", "branch": 1, "child": 2,
                                     "ticket": self.nested["ticket"], "program": receipt_survey(),
                                     "replay_policy": OPEN, "live_policy": OPEN})
        immigrant = self.mesh.carry_scoped(17, 2, 82, 29, 6, replay_policy=OPEN, live_policy=OPEN)
        half = step(self.mesh, 29, 6, immigrant)
        self.assertEqual((half["status"], len(half["pending"])), ("answered", 1))
        use_inner_receipt = receipt_survey()
        use_inner_receipt["body"]["perform"]["then"] = {"return": {"receipt": ["next", 0, "answer"]}}
        second = self.mesh.invoke(29, {"op": "fork-scoped-client", "branch": 6, "child": 7,
                                      "ticket": half["ticket"], "program": use_inner_receipt,
                                      "replay_policy": OPEN, "live_policy": OPEN})
        home = self.mesh.carry_scoped(29, 7, 83, 17, 3, replay_policy=OPEN, live_policy=OPEN)
        seal = self.mesh.invoke(29, {"op": "root-info", "root": 83})["archive"]
        earlier, later = seal["lineage"]
        self.assertEqual((earlier["child"], later["child"]), ([17, 2], [29, 7]))
        self.assertEqual((earlier["ticket"], later["ticket"]), (self.nested["ticket"], half["ticket"]))
        self.assertEqual((first["revision"], second["revision"]), (2, 3))
        self.assertEqual(digest(later["prior_program"]), earlier["new_program"])
        self.assertEqual(second["ticket"]["lineage"], digest(seal["lineage"]))
        self.assertEqual(home["ticket"]["lineage"], second["ticket"]["lineage"])
        self.assertEqual(home["event"], half["event"])
        outer = step(self.mesh, 17, 3, home)
        result = step(self.mesh, 17, 3, outer)
        self.assertEqual((result["status"], result["event"]["value"]), ("done", 8))
        self.assertEqual(self.mesh.invoke(29, {"op": "inspect-scoped", "branch": 6}), half)

    def test_fork_requires_the_original_interface_exact_past_and_receiver_replay_authority(self):
        good = receipt_survey()
        incompatible = source()["client"]["program"]
        incompatible["body"]["perform"]["arg"] = 8
        typed = dict(good, inputs={"place": "Nat"}, body={"return": 0})
        ask, = self.outer["grants"]
        fork = {"op": "fork-scoped-client", "branch": 1, "ticket": self.nested["ticket"], "child": 4,
                "program": good, "replay_policy": OPEN, "live_policy": OPEN}
        for request in (dict(fork, program=incompatible), dict(fork, program=typed),
                        dict(fork, replay_policy=except_grant(ask))):
            with self.assertRaises(ValueError):
                self.mesh.invoke(17, request)
            with self.assertRaises(ValueError):
                self.mesh.invoke(17, {"op": "inspect-scoped", "branch": 4})
            self.assertEqual(self.mesh.invoke(17, {"op": "inspect-scoped", "branch": 1}), self.nested)
        revoked = authority(self.mesh, 17, 1, self.nested, replay=except_grant(ask))
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.mesh.invoke(17, dict(fork, ticket=revoked["ticket"]))
        restored = authority(self.mesh, 17, 1, revoked)
        live_blocked = dict(fork, ticket=restored["ticket"], live_policy=except_grant(ask))
        child = self.mesh.invoke(17, live_blocked)
        self.assertEqual(child["pending"], self.nested["pending"])
        with self.assertRaisesRegex(ValueError, "grant refused"):
            step(self.mesh, 17, 4, child)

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
        native_advance = scoped_checkpoint.advance_turn

        def gate_after_advance(*args, **kwargs):
            result = native_advance(*args, **kwargs)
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
            with ThreadPoolExecutor(max_workers=2) as callers, patch.object(scoped_checkpoint, "advance_turn", gate_after_advance):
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


    def test_parent_revocation_during_native_edit_leaves_no_child(self):
        world, branch, child = 31, 9, 10
        calculated, release = Event(), Event()
        native_edit = scoped_checkpoint.edit_client
        original = source()
        # The client is waiting for plan; both issued remote calls survive
        # this replacement of the continuation after plan returns.
        program = source()["client"]["program"]
        program["body"]["perform"]["then"] = {"return": 9001}

        def pause_after_edit(kernel, image, proposed, policy, **options):
            edited = native_edit(kernel, image, proposed, policy, **options)
            self.assertEqual(edited["source"]["client"]["program"], program)
            self.assertEqual(edited["turns"], image["turns"])
            self.assertEqual([turn["status"] for turn in edited["turns"]], ["asked", "asked"])
            calculated.set()
            if not release.wait(20):
                raise TimeoutError("fork publication was not released")
            return edited

        with TemporaryDirectory() as directory:
            database = Path(directory) / "lexical.db"
            binary = native_worker()

            def invoke(request):
                with closing(Store(database, world, NativeKernel(binary))) as custodian:
                    return custodian.turn(request)

            current = invoke(dict(op="start-scoped", branch=branch, source=original, replay_policy=OPEN, live_policy=OPEN))
            for _ in range(2):
                current = invoke(dict(op="step-scoped", branch=branch, ticket=current["ticket"]))
            self.assertEqual((current["status"], current["revision"], len(current["pending"])), ("asked", 2, 2))
            fork = dict(op="fork-scoped-client", branch=branch, child=child, ticket=current["ticket"],
                        program=program, replay_policy=OPEN, live_policy=OPEN)
            revoke = dict(op="set-scoped-authority", branch=branch, ticket=current["ticket"],
                          replay_policy=OPEN, live_policy={"default": False, "exceptions": []})
            with ThreadPoolExecutor(max_workers=2) as callers, patch.object(scoped_checkpoint, "edit_client", pause_after_edit):
                pending = callers.submit(invoke, fork)
                try:
                    self.assertTrue(calculated.wait(10), "the changed continuation did not replay the pending calls")
                    # Revocation has committed before the native result returns to its publisher.
                    changed = callers.submit(invoke, revoke).result(timeout=10)
                    self.assertEqual((changed["revision"], changed["ticket"]["epoch"]), (2, 1))
                finally:
                    release.set()
                with self.assertRaisesRegex(ValueError, "ticket|authority"):
                    pending.result(timeout=10)

            self.assertEqual(invoke(dict(op="reopen-scoped", branch=branch)), changed)
            # A stale ticket cannot open a previously unclaimed child ID either.
            with self.assertRaisesRegex(ValueError, "ticket|authority"):
                invoke(dict(fork, child=child + 1))
            for absent in (child, child + 1):
                with self.assertRaisesRegex(ValueError, "unknown branch"):
                    invoke(dict(op="inspect-scoped", branch=absent))


if __name__ == "__main__":
    unittest.main()
