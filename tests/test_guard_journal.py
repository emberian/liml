"""Regraft decisions are rechecked against the shared owner's current journal."""

from contextlib import ExitStack, closing
import os
from pathlib import Path
import selectors
import sqlite3
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.resident_query import Custodian
from test_resident_store import ask, concurrent_requests


def stop_between_decision_and_commit(db, world, branch):
    from runtime.language import NativeKernel
    from runtime.resident import Store

    class PausedGuard(NativeKernel):
        def packet(self, tokens):
            result = super().packet(tokens)
            if tokens[0] == 12:
                assert result == [1, 0], result
                print("decision accepted", flush=True)
                assert sys.stdin.readline().strip() == "continue"
            return result

    class CrashBeforeCheckpoint(Store):
        def save(self, name, state):
            if state["proposal"]["outcome"]["op"] == "regraft":
                assert self.one("SELECT record FROM guarded_targets WHERE key=?",
                                str(state["proposal"]["key"]))["version"] == 1
                assert self.inspect(name, state)["events"][-1]["op"] == "regraft"
                os._exit(73)
            raise AssertionError("unexpected checkpoint")

    store = CrashBeforeCheckpoint(db, world, PausedGuard())
    store.turn({"op": "tick", "branch": branch})
    raise AssertionError("failed to reach crash point")


class GuardJournalTests(unittest.TestCase):
    WORLD = 10
    HISTORY = 12
    GROUP = 3
    KEY = 41

    def setUp(self):
        resources = ExitStack()
        self.addCleanup(resources.close)
        directory = Path(resources.enter_context(tempfile.TemporaryDirectory()))
        self.db = directory / "owner.db"
        self.first = resources.enter_context(Custodian(self.db, self.WORLD))
        self.second = resources.enter_context(Custodian(self.db, self.WORLD))
        self.lab = resources.enter_context(Custodian(directory / "lab.db", 20))

    def publish(self, events):
        self.first.call("publish-history", root=self.HISTORY, events=events, edges=[])

    def stage(self, branch, value, rest=()):
        program = [{"stage": {"history": self.HISTORY, "level": 0,
                              "group": self.GROUP,
                              "quantifier": "all", "key": self.KEY,
                              "value": value, "cite": []}},
                   {"regraft": {}}, *rest]
        self.first.call("start", branch=branch, program=program)
        self.second.call("grant", branch=branch, key=self.KEY)
        return self.first.call("tick", branch=branch)

    def test_two_ready_proposals_recheck_current_shared_version(self):
        self.publish([])
        self.assertEqual(self.stage(101, 7)["op"], "stage")
        self.assertEqual(self.stage(102, 9)["op"], "stage")
        replies = concurrent_requests(
            lambda: self.first.call("tick", branch=101),
            lambda: self.second.call("tick", branch=102),
        )
        self.assertCountEqual([r["op"] for r in replies], ["regraft", "refused"])
        loser = next(r for r in replies if r["op"] == "refused")
        self.assertEqual(loser["reason"], "version")
        winner_index = next(i for i, r in enumerate(replies) if r["op"] == "regraft")
        winner = (101, 102)[winner_index]
        expected_value = (7, 9)[winner_index]
        record = self.first.call("target", key=self.KEY)
        self.assertEqual((record["version"], record["value"]), (1, expected_value))
        self.first.crash()
        with Custodian(self.db, self.WORLD) as restarted:
            self.assertEqual(restarted.call("tick", branch=winner)["op"], "done")
            self.assertEqual(restarted.call("target", key=self.KEY), record)

    def test_regrant_cannot_resurrect_old_proposal_and_edit_is_branch_local(self):
        self.publish([])
        self.stage(101, 7)
        self.first.call("edit", branch=101, key=self.KEY, version=0, value=99)
        self.assertIsNone(self.second.call("target", key=self.KEY))
        self.first.call("revoke", branch=101, key=self.KEY)
        self.second.call("grant", branch=101, key=self.KEY)
        disposition = self.first.call("tick", branch=101)
        self.assertEqual((disposition["op"], disposition["reason"]), ("refused", "revoked"))
        self.assertIsNone(self.second.call("target", key=self.KEY))
        self.assertEqual(self.second.call("inspect", branch=101)["objects"][0]["value"], 99)

    def test_regraft_holds_the_owner_lock_through_commit_and_recovers_after_crash(self):
        self.publish([])
        self.stage(101, 17)
        with subprocess.Popen(
            [sys.executable, "-B", __file__, "--crash-regraft", str(self.db),
             str(self.WORLD), "101"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
        ) as writer:
            try:
                with selectors.DefaultSelector() as waiting:
                    waiting.register(writer.stdout, selectors.EVENT_READ)
                    self.assertTrue(waiting.select(30), "native regraft gate did not open")
                    self.assertEqual(writer.stdout.readline().strip(), "decision accepted")
                with closing(sqlite3.connect(self.db, timeout=0, isolation_level=None)) as other:
                    with self.assertRaisesRegex(sqlite3.OperationalError, "locked"):
                        other.execute("BEGIN IMMEDIATE")
                writer.stdin.write("continue\n")
                writer.stdin.flush()
                self.assertEqual(writer.wait(timeout=20), 73)
            finally:
                if writer.poll() is None:
                    writer.kill()
        recovered = self.second.call("inspect", branch=101)
        self.assertEqual(recovered["pc"], 1)
        self.assertNotIn("regraft", [event["op"] for event in recovered["events"]])
        self.assertIsNone(self.second.call("target", key=self.KEY))
        # The old successful decision did not survive the crash. Replaying
        # after revocation must consult the current policy in a new transaction.
        self.second.call("revoke", branch=101, key=self.KEY)
        self.assertEqual(self.first.call("tick", branch=101)["reason"], "revoked")
        self.assertIsNone(self.first.call("target", key=self.KEY))

    def test_side_evidence_cannot_consume_an_authored_slot(self):
        demand = [20, 4, 1, 2, 7]
        self.publish([{"id": 2, "time": 0, "site": 1, "group": self.GROUP, "demand": demand}])
        self.lab.call("publish", root=4, entries=[[1, 2, 7], [2, 2, 8]])
        self.stage(101, 5, [ask(20, 4, 2, 2)])
        blocked = self.first.call("tick", branch=101)
        self.assertEqual((blocked["op"], blocked["missing"]), ("obligations", [demand]))
        self.first.call("request-evidence", branch=101, demand=demand)
        side_q = self.second.call("tick", branch=101)["question"]
        fact = self.lab.call("answer", question=side_q)
        first = self.first.call("deliver", branch=101, statement=fact)
        duplicate = self.second.call("deliver", branch=101, statement=fact)
        self.assertEqual((first["duplicate"], duplicate["duplicate"]), (False, True))
        self.assertEqual(self.second.call("inspect", branch=101)["rows"], [])
        self.assertEqual(self.second.call("tick", branch=101)["op"], "regraft")
        normal_q = self.second.call("tick", branch=101)["question"]
        self.assertNotEqual(side_q[:3], normal_q[:3])
        answer = self.lab.call("answer", question=normal_q)
        self.first.call("deliver", branch=101, statement=answer)
        self.assertEqual(self.first.call("inspect", branch=101)["rows"], [answer])
        self.assertEqual(self.first.call("tick", branch=101)["op"], "done")

    def test_one_contrary_statement_accounts_for_both_occurrences(self):
        demand = [20, 4, 1, 2, 7]
        self.publish([{"id": i, "time": 0, "site": i, "group": self.GROUP,
                       "demand": demand} for i in (2, 3)])
        self.lab.call("publish", root=4, entries=[[1, 2, 8]])
        historical = self.stage(101, 5)["historical"]
        self.assertEqual(historical["open"], [demand, demand])
        self.first.call("request-evidence", branch=101, demand=demand)
        question = self.second.call("tick", branch=101)["question"]
        contrary = self.lab.call("answer", question=question)
        self.assertEqual(contrary, [*question, 8])
        self.first.call("deliver", branch=101, statement=contrary)

        proposal = self.second.call("inspect", branch=101)["proposal"]
        self.assertEqual(proposal["historical"], historical)
        current = proposal["current"]
        self.assertEqual(current["missing"], [demand, demand])
        self.assertEqual(current["contradicted"], [demand, demand])
        self.assertEqual(current["counterevidence"], [contrary, contrary])
        self.assertEqual(current["open"], [])
        refused = self.second.send("request-evidence", branch=101, demand=demand)
        self.assertFalse(refused["ok"])
        blocked = self.first.call("tick", branch=101)
        self.assertEqual((blocked["op"], blocked["open"]), ("obligations", []))
        self.assertIsNone(self.second.call("target", key=self.KEY))

    def test_fork_inherits_the_historical_claim_but_cannot_spend_parent_token(self):
        self.publish([])
        self.stage(101, 17)
        self.first.call("fork", branch=101, child=103)
        self.second.call("grant", branch=103, key=self.KEY)
        child = self.first.call("inspect", branch=103)
        parent = self.second.call("inspect", branch=101)
        self.assertEqual(child["proposal"]["historical"], parent["proposal"]["historical"])
        denial = self.first.call("tick", branch=103)
        self.assertEqual((denial["op"], denial["reason"]), ("refused", "identity"))
        self.assertIsNone(self.second.call("target", key=self.KEY))
        self.assertEqual(self.first.call("tick", branch=101)["op"], "regraft")
        self.assertEqual(self.second.call("target", key=self.KEY)["value"], 17)

    def test_late_answer_to_old_cut_is_archived_without_discharging_new_cut(self):
        old = [20, 4, 1, 2, 7]
        new = [20, 4, 1, 3, 7]
        self.publish([
            {"id": 2, "time": 0, "site": 0, "group": self.GROUP, "demand": old},
            {"id": 3, "time": 1, "site": 1, "group": self.GROUP, "demand": new},
        ])
        self.lab.call("publish", root=4, entries=[[1, 2, 7], [1, 3, 7]])
        self.stage(101, 9)
        self.first.call("tick", branch=101)
        self.first.call("request-evidence", branch=101, demand=old)
        inflight = self.first.call("tick", branch=101)["question"]
        old_row = self.lab.call("answer", question=inflight)

        # The two independent events can exchange ranks. Keep the pending
        # recipient offline from Lab until the new program has changed its view.
        rerank = {"refoliate": {"target": 101, "level": 0, "cite": [],
                               "rank": {"eq": [{"event": "id"}, 2]}}}
        self.second.call("start", branch=102, program=[rerank])
        before = self.first.call("inspect", branch=101)
        refused = self.second.send("tick", branch=102)
        self.assertFalse(refused["ok"])
        self.assertEqual(self.first.call("inspect", branch=101), before)
        self.assertEqual(self.second.call("inspect", branch=102)["pc"], 0)
        self.second.call("allow-observer", branch=101, editor=102)
        self.assertEqual(self.second.call("tick", branch=102)["op"], "refoliate")
        self.assertTrue(self.first.call("deliver", branch=101, statement=old_row)["accepted"])
        residual = self.first.call("tick", branch=101)
        self.assertEqual((residual["op"], residual["missing"]), ("obligations", [new]))
        self.assertIsNone(self.second.call("target", key=self.KEY))
        self.second.call("request-evidence", branch=101, demand=new)
        current = self.first.call("tick", branch=101)["question"]
        new_row = self.lab.call("answer", question=current)
        self.first.call("deliver", branch=101, statement=new_row)
        self.assertEqual(self.first.call("tick", branch=101)["op"], "regraft")
        citations = self.second.call("target", key=self.KEY)["citations"]
        self.assertIn(new_row, citations)
        self.assertNotIn(old_row, citations)
        self.assertTrue(self.second.call("deliver", branch=101, statement=old_row)["duplicate"])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--crash-regraft"]:
        stop_between_decision_and_commit(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        unittest.main()
