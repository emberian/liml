"""Use separate stores and real workers to exercise the authored Town/Lab contract."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from examples.resident_query import Custodian, LAB, TOWN, field, instrument, origins_own_sensor, publish


class IndependentWorldTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.town = Custodian(root / "town" / "world.db", TOWN).start()
        self.addCleanup(self.town.close)
        self.lab = Custodian(root / "lab" / "world.db", LAB).start()
        self.addCleanup(self.lab.close)
        publish(self.lab)

    def test_authored_forks_ask_different_questions_and_cite_each_step(self):
        town, lab = self.town, self.lab
        town.call("start", branch=1, program=instrument())
        q0 = town.call("tick", branch=1)["question"]
        introduced = lab.call("answer", question=q0)
        self.assertEqual(introduced, [*q0, 41])
        town.call("deliver", branch=1, statement=introduced)
        self.assertEqual(town.call("tick", branch=1), {"op": "need", "params": ["select"]})
        before = town.call("inspect", branch=1)

        # Generate two new queries from precisely the same captured evidence.
        for child, selector, sensor, expected in [
            (2, origins_own_sensor(), 41, 1),
            (3, {"add": [field(0, "answer"), 1]}, 42, 0),
        ]:
            town.call("fork", branch=1, child=child)
            town.call("fill", branch=child, bindings={"select": selector})
            q1 = town.call("tick", branch=child)["question"]
            self.assertEqual(q1[:2], [TOWN, child])
            self.assertEqual(q1[3:], [introduced[3], introduced[4] + 1, 4, sensor])
            observed = lab.call("answer", question=q1)
            town.call("deliver", branch=child, statement=observed)
            self.assertEqual(town.call("tick", branch=child)["op"], "put")
            self.assertEqual(town.call("tick", branch=child)["op"], "done")
            state = town.call("inspect", branch=child)
            self.assertEqual(state["rows"], [introduced, observed])
            asked = [event for event in state["events"] if event["op"] == "ask" and event["question"] == q1]
            self.assertEqual([event["citations"] for event in asked], [[introduced]])
            self.assertEqual(len(state["objects"]), 1)
            obj = state["objects"][0]
            self.assertEqual((obj["key"], obj["value"], obj["version"]), (41, expected, 1))
            self.assertEqual(obj["citations"], [introduced, observed])

        self.assertEqual(town.call("inspect", branch=1), before)
        self.assertEqual(town.call("tick", branch=1)["op"], "need")

    def test_crashes_retries_and_independent_replay(self):
        town, lab = self.town, self.lab
        query = {"world": LAB, "root": 8, "method": 4, "arg": 41}
        program = [
            {"ask": query},
            {"put": {"key": field(0, "arg"), "version": 0, "value": field(0, "answer"),
                     "cite": [0]}},
        ]
        town.call("start", branch=11, program=program)
        q = town.call("tick", branch=11)["question"]

        # The relay sees a genuine answer to another live question with the same value.
        lab.call("publish", root=99, entries=[[4, 41, 1]])
        town.call("start", branch=12, program=[{"ask": {**query, "root": 99}}])
        q_other = town.call("tick", branch=12)["question"]
        unrelated = lab.call("answer", question=q_other)
        self.assertEqual(unrelated, [*q_other, 1])
        self.assertFalse(town.send("deliver", branch=11, statement=unrelated)["ok"])
        self.assertEqual(town.call("tick", branch=11)["question"], q)
        self.assertEqual(town.call("inspect", branch=11)["rows"], [])

        # Drop the correct Lab return after Lab's commit. Recover Town while Lab is offline.
        first_reply = lab.call("answer", question=q)
        self.assertEqual(first_reply, [*q, 1])
        lab.crash()
        town.crash()
        town.start()
        self.assertEqual(town.call("tick", branch=11)["question"], q)
        lab.start()
        resent = lab.call("answer", question=q)
        self.assertEqual(resent, first_reply)

        # Drop Town's acknowledgement, restart, and deliver again.
        self.assertFalse(town.call("deliver", branch=11, statement=resent)["duplicate"])
        town.crash()
        town.start()
        self.assertTrue(town.call("deliver", branch=11, statement=resent)["duplicate"])
        self.assertEqual(town.call("tick", branch=11)["op"], "put")
        town.crash()
        lab.crash()

        # Neither audit query can contact the other world. A replay of the final
        # tick must see the spent program counter and the single committed edit.
        town.start()
        state = town.call("inspect", branch=11)
        self.assertEqual(state["rows"], [resent])
        self.assertEqual(len(state["objects"]), 1)
        obj = state["objects"][0]
        self.assertEqual((obj["key"], obj["version"], obj["value"]), (41, 1, 1))
        self.assertEqual(obj["citations"], [resent])
        self.assertEqual(town.call("tick", branch=11)["op"], "done")
        self.assertTrue(town.call("deliver", branch=11, statement=resent)["duplicate"])
        self.assertEqual(town.call("inspect", branch=11)["objects"], [obj])
        town.crash()
        lab.start()
        self.assertEqual(lab.call("explain", question=q), resent)
        self.assertEqual(lab.call("explain", question=q_other), unrelated)

    def test_genuine_reply_for_different_root_alone_is_refused(self):
        town, lab = self.town, self.lab
        lab.call("publish", root=9, entries=[[4, 41, 1]])
        town.call("start", branch=1, program=[
            {"ask": {"world": LAB, "root": 8, "method": 4, "arg": 41}}
        ])
        expected = town.call("tick", branch=1)["question"]
        # Simulate a relay fault before issuance. Lab really accepts this altered
        # question at another immutable root. All other question fields match.
        misrouted = expected.copy()
        misrouted[4] = 9
        wrong = lab.call("answer", question=misrouted)
        self.assertEqual(wrong, [*misrouted, 1])
        self.assertFalse(town.send("deliver", branch=1, statement=wrong)["ok"])
        self.assertEqual(town.call("tick", branch=1)["question"], expected)
        self.assertEqual(town.call("inspect", branch=1)["rows"], [])

    def test_write_guard_conflict_keeps_exact_evidence(self):
        town, lab = self.town, self.lab
        program = [
            {"ask": {"world": LAB, "root": 8, "method": 4, "arg": 41}},
            {"put": {"key": 41, "version": 0, "value": field(0, "answer"), "cite": [0]}},
        ]
        town.call("start", branch=4, program=program)
        q = town.call("tick", branch=4)["question"]
        statement = lab.call("answer", question=q)
        # A local writer advances the object while the resident is suspended.
        town.call("edit", branch=4, key=41, version=0, value=9)
        town.call("deliver", branch=4, statement=statement)
        rejected = town.call("tick", branch=4)
        self.assertEqual(rejected["op"], "conflict")
        self.assertEqual(rejected["citations"], [statement])
        town.crash()
        town.start()
        state = town.call("inspect", branch=4)
        self.assertEqual(state["rows"], [statement])
        obj, = state["objects"]
        self.assertEqual((obj["version"], obj["value"], obj["citations"]), (1, 9, []))


if __name__ == "__main__":
    unittest.main()
