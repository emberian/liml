"""Order-sensitive policy and evidence checks through the public resident protocol."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.mesh import Mesh, local_member


OWNER, REVIEW, HISTORY = 1, 2, 90
METHOD, ROOT = 5, 12
BLOCKED = [REVIEW, ROOT, METHOD, 7, 1]
APPROVED = [REVIEW, ROOT, METHOD, 8, 6]


class RegraftOrderTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.mesh = Mesh({
            world: local_member(world, Path(directory.name) / f"{world}.sqlite")
            for world in (OWNER, REVIEW)
        })
        self.addCleanup(self.mesh.close)
        self.mesh.invoke(REVIEW, {"op": "publish", "root": ROOT,
                                  "entries": [[METHOD, 7, 0], [METHOD, 8, 6]]})
        events = [
            {"id": 10, "time": 0, "site": 0, "group": 9, "demand": APPROVED},
            {"id": 20, "time": 1, "site": 1, "group": 3, "demand": BLOCKED},
            {"id": 30, "time": 1, "site": 2, "group": 4, "demand": APPROVED},
        ]
        self.owner("publish-history", root=HISTORY, events=events, edges=[[10, 20], [10, 30]])

    def owner(self, op, **fields):
        return self.mesh.invoke(OWNER, {"op": op, **fields})

    def advance(self, branch):
        return self.mesh.advance(OWNER, branch)

    def prepare_offer(self, branch, key, quantifier, group, demand):
        world, root, method, arg, _ = demand
        self.owner("start", branch=branch, program=[
            {"ask": {"world": world, "root": root, "method": method, "arg": arg}},
            {"stage": {"history": HISTORY, "level": 1, "group": group, "quantifier": quantifier,
                       "key": key, "value": branch, "cite": [0]}},
            {"regraft": {}},
        ])
        self.owner("grant", branch=branch, key=key)
        fact = self.advance(branch)["statement"]
        historical = self.advance(branch)["historical"]
        return fact, historical

    def revise(self, clock_branch, recipient, rank):
        self.owner("start", branch=clock_branch, program=[
            {"refoliate": {"target": recipient, "level": 1, "rank": rank, "cite": []}},
        ])
        # The writer chooses which resident may alter the live view that
        # gates its edit. An unauthorized clock cannot make an empty "all" pass.
        prior_view = self.owner("inspect", branch=recipient)["proposal"]["current"]
        with self.assertRaisesRegex(ValueError, "authorized observer"):
            self.advance(clock_branch)
        self.assertEqual(self.owner("inspect", branch=recipient)["proposal"]["current"], prior_view)
        self.owner("allow-observer", branch=recipient, editor=clock_branch)
        return self.advance(clock_branch)["current"]

    def test_revoked_token_is_terminal_even_when_evidence_is_open(self):
        fact, history = self.prepare_offer(1, 71, "all", 3, BLOCKED)
        self.assertEqual(fact[-1], 0)
        self.assertEqual(history["missing"], [BLOCKED])
        self.assertEqual(self.advance(1)["op"], "obligations")
        self.owner("revoke", branch=1, key=71)
        refused = self.advance(1)
        self.assertEqual((refused["op"], refused["reason"]), ("refused", "revoked"))
        self.assertIsNone(self.owner("target", key=71))

        # The same key can still receive a *different* resident's valid offer.
        self.prepare_offer(2, 71, "all", 4, APPROVED)
        accepted = self.advance(2)["target"]
        self.assertEqual((accepted["value"], accepted["version"]), (2, 1))
        self.owner("grant", branch=1, key=71)
        self.assertEqual(self.advance(1), refused)
        self.assertEqual(self.owner("target", key=71), accepted)
        archive = self.owner("inspect", branch=1)
        self.assertEqual((archive["rows"], archive["proposal"]["historical"]), ([fact], history))

    def test_empty_fiber_separates_universal_and_existential_then_recovers_old_witness(self):
        _, all_history = self.prepare_offer(1, 71, "all", 3, BLOCKED)
        witness, any_history = self.prepare_offer(2, 72, "any", 4, APPROVED)
        self.assertFalse(all_history["ready"])
        self.assertTrue(any_history["ready"])

        # Preserve every causal edge, but put all events after the selected level.
        later = {"add": [{"event": "time"}, 10]}
        vacuous = self.revise(31, 1, later)
        empty = self.revise(32, 2, later)
        for view in (vacuous, empty):
            self.assertEqual((view["members"], view["missing"], view["witnesses"]), ([], [], []))
        self.assertTrue(vacuous["ready"])
        self.assertFalse(empty["ready"])
        self.assertEqual(self.advance(1)["op"], "regraft")
        self.assertEqual(self.advance(2)["op"], "obligations")
        self.assertIsNone(self.owner("target", key=72))

        restored = self.revise(33, 2, {"event": "time"})
        self.assertTrue(restored["ready"])
        self.assertEqual(restored["witnesses"], [witness])
        state = self.owner("inspect", branch=2)
        self.assertEqual((state["rows"], state["proposal"]["historical"]), ([witness], any_history))
        self.assertEqual(self.advance(2)["op"], "regraft")


if __name__ == "__main__":
    unittest.main()
