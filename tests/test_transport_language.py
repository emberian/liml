"""Authored proof-transport code runs with its ordinary and case-local inputs."""
from contextlib import closing
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.forms import quote_form, read_form
from runtime.language import NativeKernel, instantiate, plan, transport_selection
from runtime.refine import refine_read
from runtime.resident import Store


def await_common(policy=None, cite=()):
    body = {"world": 20, "root": 81, "anchor": 0, "cite": list(cite)}
    if policy is not None:
        body["transport"] = policy
    return {"await-common": body}


ASK = {"ask": {"world": 10, "root": 7, "method": 1, "arg": 2}}
ROW = [10, 1, 0, 10, 7, 1, 2, 1]
SAME = {"add": [1, {"case": "id"}]}
OLD = {"scope": [1, 10, 1, 0, 80, 3, 7, 0, 0, 0, 0, 0],
       "cases": [[0, [4]], [2, [4, 9]], [3, [4]]]}
NEW = {"scope": [1, 10, 1, 0, 90, 3, 8, 0, 0, 0, 0, 0],
       "cases": [[3, [9]], [2, [4, 9]], [1, [4]], [0, [4]]]}


class TransportLanguageTests(unittest.TestCase):
    def setUp(self):
        self.kernel = NativeKernel()

    def select(self, source):
        tape = plan([await_common(source)], [], 0, {}, self.kernel)["transport"]
        return transport_selection(self.kernel, [], tape, OLD, NEW, 4)

    def test_target_case_lowering_and_donor_identity(self):
        for field, value in (("candidate", 4), ("old_history", 80), ("new_history", 90),
                             ("old_level", 7), ("new_level", 8)):
            with self.subTest(field=field):
                self.assertEqual(self.select({"if": [
                    {"eq": [{"case": field}, value]}, SAME, 0]}), [3, 2, 0])
        self.assertEqual(self.select({"if": [{"case": "accepts"}, SAME, 0]}), [2, 0])
        self.assertEqual(self.select({"if": [{"case": "existed"}, 0, SAME]}), [])
        self.assertEqual(self.select(1), [0])  # Offer the proof from event zero.
        self.assertEqual(self.select(0), [])

    def test_no_synthetic_row_escape_or_unbound_read(self):
        bad = [
            [await_common({"field": [0, "answer"]})],
            [ASK, await_common({"field": [1, "answer"]}, [0])],
            [ASK, await_common({"field": [0, "answer"]})],
            [await_common({"case": "time"})],
            [await_common({"event": "id"})],
            [await_common({"witness": 0})],
            [{"ask": {**ASK["ask"], "arg": {"case": "id"}}}],
            [{"refoliate": {"target": 1, "level": 1, "rank": {"case": "id"}, "cite": []}}],
        ]
        for source in bad:
            with self.subTest(source=source), self.assertRaises(ValueError):
                instantiate(source, {})

    def test_regrown_case_has_archive_evidence_and_was_absent(self):
        # Event 1 was culled before OLD; a prior fiber already contributed
        # its proof. History-sensitive code can deliberately withhold it.
        archived = {0, 1, 2, 3}
        for policy, wanted in ((SAME, [3, 2, 1, 0]),
                               ({"if": [{"case": "existed"}, SAME, 0]}, [3, 2, 0]),
                               ({"if": [{"case": "existed"}, 0, SAME]}, [1])):
            step = plan([await_common(policy)], [], 0, {}, self.kernel)
            self.assertEqual(transport_selection(self.kernel, [], step["transport"],
                                                 OLD, NEW, 4, archived_ids=archived), wanted)

    def test_refinement_and_prior_witness_read(self):
        policy = {"if": [{"eq": [{"field": [0, "answer"]}, {"witness": 0}]}, SAME, 0]}
        program = [ASK, await_common(), await_common(policy, [0])]
        refined = read_form(refine_read(quote_form(program, []), 0, [ASK, ASK]))
        rows = [ROW, [10, 1, 1, 10, 7, 1, 2, 3]]
        for witness, selection in ((3, [3, 2, 0]), (1, [])):
            step = plan(refined, rows, 3, {}, self.kernel, witnesses=[witness])
            self.assertEqual((step["cite"], step["witness_reads"]), ([1], [0]))
            self.assertEqual(transport_selection(self.kernel, rows, step["transport"],
                                                 OLD, NEW, 4), selection)
        with self.assertRaisesRegex(ValueError, "current witness"):
            plan(refined, rows, 3, {}, self.kernel, witnesses=[None])

    def test_emit_plant_fill_and_open_hole(self):
        stage = {"stage": {"history": 80, "level": 0, "group": 3, "quantifier": "all",
                           "key": 12, "value": 0, "cite": []}}
        policy = {"if": [{"eq": [{"case": "candidate"}, {"param": "candidate"}]},
                         {"param": "offer"}, 0]}
        template = [stage, await_common(policy), {"regraft": {"value": {"witness": 0}}}]
        with closing(Store(":memory:", 30, self.kernel)) as maker:
            maker.turn({"op": "start", "branch": 1, "program": [
                {"emit": {"program": template, "bind": {"candidate": 4}, "cite": []}}]})
            gift = maker.turn({"op": "tick", "branch": 1})["form"]
        with closing(Store(":memory:", 10, self.kernel)) as receiver:
            receiver.turn({"op": "publish-history", "root": 80, "edges": [],
                           "events": [{"id": 0, "group": 3, "time": 0, "site": 0,
                                       "demand": [10, 7, 1, 2, 1], "accepts": [4]}]})
            receiver.turn({"op": "plant", "branch": 1, "form": gift})
            receiver.turn({"op": "grant", "branch": 1, "key": 12})
            self.assertEqual(receiver.turn({"op": "tick", "branch": 1})["op"], "stage")
            self.assertEqual(receiver.turn({"op": "tick", "branch": 1}),
                             {"op": "need", "params": ["offer"]})
            receiver.turn({"op": "fill", "branch": 1, "bindings": {"offer": SAME}})
            opened = receiver.turn({"op": "tick", "branch": 1})
            self.assertEqual(opened["question"]["claim"]["cases"], [[0, [4]]])
            state = receiver.turn({"op": "inspect", "branch": 1})
            tape = plan(state["program"], [], 1, {}, self.kernel)["transport"]
            self.assertEqual(transport_selection(self.kernel, [], tape, OLD, NEW, 4), [3, 2, 0])
            self.assertEqual(transport_selection(self.kernel, [], tape, OLD, NEW, 9), [])


if __name__ == "__main__":
    unittest.main()
