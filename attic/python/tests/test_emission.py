"""A resident sends a program shaped by evidence to a third independent store."""
from contextlib import ExitStack
from pathlib import Path
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from examples.resident_query import Custodian


def instrument(channel):
    # 'place' and 'source' are deliberately left to the eventual recipient.
    return [
        {"ask": {"world": {"param": "place"}, "root": {"param": "source"},
                 "method": 10, "arg": channel}},
        {"put": {"key": 77, "version": 0, "value": {"field": [0, "answer"]}, "cite": [0]}},
    ]


def publisher(root, citations):
    return [
        {"put": {"key": 77, "version": 0, "value": 707, "cite": []}},
        {"ask": {"world": 22, "root": root, "method": 2, "arg": 9}},
        {"emit": {"program": instrument({"param": "channel"}),
                  "bind": {"channel": {"field": [0, "answer"]}}, "cite": citations}},
    ]


class EmissionTests(unittest.TestCase):
    def test_cited_output_survives_crash_and_runs_under_recipient_custody(self):
        with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
            town, lab, colony = [stack.enter_context(Custodian(Path(temp) / f"{world}.db", world))
                                 for world in (11, 22, 33)]
            refused = town.send("start", branch=1, program=publisher(7, []))
            self.assertFalse(refused["ok"])
            self.assertFalse(town.send("inspect", branch=1)["ok"])

            # The same published source chooses different instruments according
            # to which pinned Lab reading it receives.
            colony.call("publish", root=12, entries=[[10, 4, 80], [10, 5, 90]])
            for branch, root, channel in [(1, 7, 4), (2, 8, 5)]:
                lab.call("publish", root=root, entries=[[2, 9, channel]])
                town.call("start", branch=branch, program=publisher({"param": "calibration"}, [0]))
                town.call("fill", branch=branch, bindings={"calibration": root})
                self.assertIsNone(town.call("output", branch=branch))
                town.call("tick", branch=branch)  # publisher owns object 77
                question = town.call("tick", branch=branch)["question"]
                fact = lab.call("answer", question=question)
                town.call("deliver", branch=branch, statement=fact)
                emission = town.call("tick", branch=branch)
                body = {"version": 1, "program": instrument(channel)}
                self.assertEqual(emission, {"op": "emit", "form": body, "citations": [fact]})

                # Lose the terminal response. Issuer can explain the original
                # reading while Town is offline. Then Town recovers with Lab down.
                town.crash()
                self.assertEqual(lab.call("explain", question=question), fact)
                lab.crash()
                town.start()
                self.assertEqual(town.call("tick", branch=branch), emission)
                state = town.call("inspect", branch=branch)
                self.assertEqual(state["pc"], 3)
                self.assertEqual(len([e for e in state["events"] if e["op"] == "emit"]), 1)
                form = town.call("output", branch=branch)
                self.assertEqual(form, body)
                town.crash()

                # Only the source form crosses. Colony chooses the world and
                # root, and creates its own request, citation and object 77.
                colony.call("plant", branch=branch, form=form)
                fresh = colony.call("inspect", branch=branch)
                self.assertEqual((fresh["rows"], fresh["objects"], fresh["parent"]), ([], [], None))
                self.assertEqual(colony.call("tick", branch=branch),
                                 {"op": "need", "params": ["place", "source"]})
                colony.call("fill", branch=branch, bindings={"place": 33, "source": 12})
                local_q = colony.call("tick", branch=branch)["question"]
                self.assertEqual(local_q, [33, branch, 0, 33, 12, 10, channel])
                self.assertFalse(colony.send("deliver", branch=branch, statement=fact)["ok"])
                local_fact = colony.call("answer", question=local_q)
                colony.call("deliver", branch=branch, statement=local_fact)
                outcome = colony.call("tick", branch=branch)
                self.assertEqual(outcome["citations"], [local_fact])
                self.assertEqual(outcome["value"], {4: 80, 5: 90}[channel])

                colony.crash()
                colony.start()
                objects = colony.call("inspect", branch=branch)["objects"]
                self.assertEqual(objects, [{k: v for k, v in outcome.items() if k != "op"}])
                self.assertEqual(colony.call("explain", question=local_q), local_fact)
                town.start()
                lab.start()
                self.assertEqual(town.call("inspect", branch=branch)["objects"][0]["value"], 707)


if __name__ == "__main__":
    unittest.main()
