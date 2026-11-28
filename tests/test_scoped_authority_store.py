"""Execute source-defined local grant counters at a durable scoped call boundary."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples import scoped_family as survey
from examples.scoped_handoff import OPEN, source
from runtime import scoped_checkpoint
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store
from runtime.scoped_policy import ACTIONS, FIELDS, INPUTS


def counter(limit, initial=0, *, calls_only=False):
    state = {"param": "state"}
    exhausted = {"eq": [state, limit]}
    charge = {"eq": [{"param": "action"}, ACTIONS.index("call")]} if calls_only else True
    admits = {"if": [charge, {"if": [exhausted, False, True]}, True]}
    next_state = {"if": [charge, {"add": [state, 1]}, state]}
    return {"program": {"inputs": INPUTS, "operations": {}, "result": ["Pair", "Bool", "Nat"],
                        "body": {"return": {"pair": [admits, next_state]}}}, "state": initial}


class GrantReceiptTestCase(unittest.TestCase):
    def assert_spent(self, result, balances):
        receipt = result["local_grant_receipt"]
        self.assertEqual((receipt["initial"], receipt["final"]), (balances[0], balances[-1]))
        self.assertEqual([move["grant"] for move in receipt["moves"]], result["grants"])
        self.assertEqual([move["after"] for move in receipt["moves"]], balances[1:])
        for before, move in zip(balances, receipt["moves"]):
            fields = dict(zip(FIELDS, move["inputs"], strict=True))
            action, sender, receiver, _, _ = move["grant"]
            self.assertEqual((fields["state"], fields["action"]), (before, ACTIONS.index(action)))
            self.assertEqual([fields["sender_vat"], fields["sender_branch"]], sender)
            self.assertEqual([fields["receiver_vat"], fields["receiver_branch"]], receiver)


class ScopedAuthorityStore(GrantReceiptTestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        members = {w: local_member(w, Path(directory.name) / f"{w}.sqlite") for w in (17, 29)}
        self.mesh = Mesh(members)
        self.addCleanup(self.mesh.close)

    def invoke(self, world, branch, op, **args):
        return self.mesh.invoke(world, dict(op=op, branch=branch, **args))

    def start(self, live):
        return self.invoke(17, 1, "start-scoped", source=source(), replay_policy=OPEN, live_policy=live)

    def step(self, world, branch, result):
        return self.invoke(world, branch, "step-scoped", ticket=result["ticket"])

    def set_live(self, world, branch, result, live):
        return self.invoke(world, branch, "set-scoped-authority", ticket=result["ticket"],
                           replay_policy=OPEN, live_policy=live)

    def test_counter_spends_on_boot_and_rolls_back_a_partially_paid_nested_call(self):
        policy = counter(12)
        started = self.start(policy)
        payments = len(started["grants"])
        self.assertGreater(payments, 1)
        self.assert_spent(started, list(range(payments + 1)))
        self.assertEqual(self.start(policy), dict(started, duplicate=True))
        ledger = self.invoke(17, 1, "inspect")
        self.assertEqual(ledger["live_policy"]["state"], payments)

        outer = self.step(17, 1, started)
        self.assert_spent(outer, [payments, payments + 1])
        one_call = self.set_live(17, 1, outer, counter(1, calls_only=True))
        self.assertNotIn("local_grant_receipt", one_call)
        before = self.invoke(17, 1, "inspect")
        # One turn first revalidates the outer call, then requests the nested
        # survey. Exhaustion on the second grant must release the first debit.
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.step(17, 1, one_call)
        self.assertEqual(self.invoke(17, 1, "inspect"), before)
        self.assertEqual(before["live_policy"]["state"], 0)

        enough = self.set_live(17, 1, one_call, counter(2, calls_only=True))
        nested = self.step(17, 1, enough)
        self.assertEqual((nested["status"], len(nested["pending"])), ("asked", 2))
        self.assert_spent(nested, [0, 1, 2])
        self.assertEqual(self.step(17, 1, enough), dict(nested, duplicate=True))
        with self.assertRaisesRegex(ValueError, "different command"):
            self.invoke(17, 1, "step-scoped", ticket=enough["ticket"], edition=1)
        self.assertEqual(self.invoke(17, 1, "inspect")["live_policy"]["state"], 2)

    def test_replay_and_handoff_account_for_local_authority_separately_at_each_vat(self):
        original = self.start(counter(30))
        outer = self.step(17, 1, original)
        nested = self.step(17, 1, outer)
        source_receipt = nested["local_grant_receipt"]
        replay, live = counter(3, calls_only=True), counter(50, initial=40)

        def carry(policy):
            return self.mesh.carry_scoped(17, 1, 80, 29, 2, replay_policy=policy, live_policy=live)

        with self.assertRaisesRegex(ValueError, "grant refused"):
            carry(counter(2, calls_only=True))
        with self.assertRaisesRegex(ValueError, "unknown branch"):
            self.invoke(29, 2, "inspect-scoped")

        imported = carry(replay)
        self.assertNotIn("local_grant_receipt", imported)
        self.assertEqual(imported["pending"], nested["pending"])
        self.assertEqual(imported["ticket"]["image"], nested["ticket"]["image"])
        seal = self.mesh.invoke(17, {"op": "root-info", "root": 80})["archive"]
        self.assertNotIn("local_grant_receipt", seal)
        for record in [seal["image"]["boot"], *seal["image"]["turns"]]:
            self.assertNotIn("local_grant_receipt", record)
        for _ in range(2):
            self.assertEqual(self.invoke(29, 2, "reopen-scoped"), imported)
        ledger = self.invoke(29, 2, "inspect")
        self.assertEqual((ledger["replay_policy"]["state"], ledger["live_policy"]["state"]), (0, 40))

        paid = self.step(29, 2, imported)
        self.assertEqual(paid["status"], "answered")
        self.assert_spent(paid, list(range(40, 41 + len(paid["grants"]))))
        self.assertEqual(paid["event"]["row"][-2:], [7, 8])
        self.assertNotEqual(paid["local_grant_receipt"], source_receipt)
        self.assertEqual(self.invoke(17, 1, "inspect-scoped"), nested)
        client = source()["client"]["program"]
        client["body"]["perform"]["then"] = {"return": {"param": "next"}}
        # The new history contains more than three calls. It is still recorded,
        # and a later verified reopening requires a replay policy that admits it.
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.invoke(29, 2, "reopen-scoped")
        self.assertEqual(self.invoke(29, 2, "inspect-scoped"), paid)
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.invoke(29, 2, "fork-scoped-client", ticket=paid["ticket"], child=3, program=client,
                        replay_policy=OPEN, live_policy=counter(100, initial=93))
        # A fork retains the public execution and selects its own live balance.
        replenished = self.set_live(29, 2, paid, live)
        forked = self.invoke(29, 2, "fork-scoped-client", ticket=replenished["ticket"], child=3, program=client,
                             replay_policy=OPEN, live_policy=counter(100, initial=93))
        self.assertNotIn("local_grant_receipt", forked)
        self.assertEqual(self.invoke(29, 3, "inspect")["live_policy"]["state"], 93)
        self.assertEqual(self.invoke(29, 2, "inspect")["live_policy"]["state"], 40)

    def test_changing_a_parked_family_pays_for_both_bindings_once(self):
        parked = survey.survey_return(self.mesh, 17, 1, 0, OPEN)
        self.assertEqual(parked["event"]["missing"], [survey.WEST_FACT])
        replay = survey.policy(survey.WEST_FACT, survey.EXTRA_FACT)
        live = dict(counter(100), grounds=[survey.WEST_FACT])
        ready = survey.set_cut(self.mesh, 17, 1, parked, replay, live)

        grown = survey.step(self.mesh, 17, 1, ready, edition=survey.GROWN)
        self.assertEqual(grown["status"], "family-wait")
        self.assertEqual(grown["event"]["missing"], [survey.EXTRA_FACT])
        self.assertEqual(grown["event"]["row"], parked["event"]["row"])
        self.assert_spent(grown, list(range(len(grown["grants"]) + 1)))
        grant = next(row for row in grown["grants"] if row[0] == "strengthen")
        old_binding = next(row[4] for row in parked["grants"] if row[0] == "return")
        self.assertNotEqual(grant[4], old_binding)
        for binding in [old_binding, grant[4]]:
            self.assertEqual([g[0] for g in grown["grants"] if g[4] == binding and g[0] in ("call", "return")],
                             ["call", "return"])

        cached = survey.step(self.mesh, 17, 1, ready, edition=survey.GROWN)
        self.assertEqual(cached, dict(grown, duplicate=True))
        another = [*survey.GROWN[:2], 2, survey.GROWN[3]]
        with self.assertRaisesRegex(ValueError, "different command"):
            survey.step(self.mesh, 17, 1, ready, edition=another)
        self.assertEqual(self.invoke(17, 1, "reopen-scoped"), grown)
        self.assertEqual(self.invoke(17, 1, "inspect")["live_policy"]["state"], len(grown["grants"]))


class ScopedBudgetRace(GrantReceiptTestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.db = Path(directory.name) / "lexical.db"
        self.binary = native_worker()
        self.program = {"inputs": INPUTS, "operations": {}, "result": ["Pair", "Bool", "Nat"],
                        "body": {"return": {"pair": [{"eq": [{"param": "state"}, 0]}, 1]}}}
        boot = self.turn("start-scoped", source=source(), replay_policy=OPEN, live_policy=OPEN)
        self.ready = self.turn("set-scoped-authority", ticket=boot["ticket"],
                               replay_policy=OPEN, live_policy={"program": self.program, "state": 0})

    def turn(self, op, **args):
        with closing(Store(self.db, 31, NativeKernel(self.binary))) as store:
            return store.turn(dict(op=op, branch=9, **args))

    def test_two_native_calculations_spend_one_grant(self):
        calculated = Barrier(2)
        native_advance = scoped_checkpoint.advance_turn

        def meet_after_spend(*args, **kwargs):
            image, observed, live, receipt = native_advance(*args, **kwargs)
            self.assertEqual((observed["status"], live["state"]), ("asked", 1))
            self.assert_spent(dict(observed, local_grant_receipt=receipt), [0, 1])
            # Both have independently evaluated state zero before either may commit.
            calculated.wait(timeout=10)
            return image, observed, live, receipt

        ticket = self.ready["ticket"]
        with ThreadPoolExecutor(max_workers=2) as writers, patch.object(scoped_checkpoint, "advance_turn", meet_after_spend):
            attempts = [writers.submit(self.turn, "step-scoped", ticket=ticket) for _ in range(2)]
            outcomes = [attempt.result(timeout=20) for attempt in attempts]
        self.assertCountEqual([out["duplicate"] for out in outcomes], [False, True])
        committed, cached = sorted(outcomes, key=lambda out: out["duplicate"])
        self.assertEqual((committed["status"], committed["revision"]), ("asked", 1))
        self.assert_spent(committed, [0, 1])
        self.assertEqual(cached, dict(committed, duplicate=True))
        self.assertEqual(self.turn("step-scoped", ticket=ticket), cached)
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.turn("step-scoped", ticket=committed["ticket"])
        state = self.turn("inspect")
        self.assertEqual(state["live_policy"]["state"], 1)
        self.assertEqual(state["local_grant_receipt"], committed["local_grant_receipt"])
        self.assertEqual([t["status"] for t in state["image"]["turns"]], ["asked"])
        self.assertEqual([e["op"] for e in state["events"]].count("step-scoped"), 1)
        self.assertEqual(self.turn("reopen-scoped"), committed)

    def test_revocation_discards_calculated_grant_receipt_and_balance(self):
        computed, release = Event(), Event()
        native_advance = scoped_checkpoint.advance_turn

        def pause_after_spend(*args, **kwargs):
            image, observed, live, receipt = native_advance(*args, **kwargs)
            self.assert_spent(dict(observed, local_grant_receipt=receipt), [0, 1])
            computed.set()
            if not release.wait(20):
                raise TimeoutError("grant calculation was not released")
            return image, observed, live, receipt

        ticket = self.ready["ticket"]
        with ThreadPoolExecutor(max_workers=2) as writers, patch.object(scoped_checkpoint, "advance_turn", pause_after_spend):
            pending = writers.submit(self.turn, "step-scoped", ticket=ticket)
            try:
                self.assertTrue(computed.wait(10), "the old budget did not reach a native spend")
                changed = writers.submit(self.turn, "set-scoped-authority", ticket=ticket, replay_policy=OPEN,
                                         live_policy={"program": self.program, "state": 27}).result(timeout=10)
            finally:
                release.set()
            with self.assertRaisesRegex(ValueError, "different command"):
                pending.result(timeout=10)

        self.assertNotIn("local_grant_receipt", changed)
        self.assertEqual((changed["status"], changed["revision"], changed["ticket"]["epoch"]),
                         ("started", 0, ticket["epoch"] + 1))
        with self.assertRaisesRegex(ValueError, "grant refused"):
            self.turn("step-scoped", ticket=changed["ticket"])
        state = self.turn("inspect")
        self.assertEqual(state["live_policy"]["state"], 27)
        self.assertNotIn("local_grant_receipt", state)
        self.assertEqual(state["image"]["turns"], [])
        self.assertNotIn("step-scoped", [e["op"] for e in state["events"]])
        self.assertEqual(self.turn("reopen-scoped"), changed)


if __name__ == "__main__":
    unittest.main()
