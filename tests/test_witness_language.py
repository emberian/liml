"""The source's two binders stay distinct through editing, proof wait and use."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.forms import quote_form, read_form
from runtime.language import NativeKernel, instantiate, plan, witness_reads_at
from runtime.refine import refine_read


ASK = {"ask": {"world": 7, "root": 9, "method": 1, "arg": 3}}
HOLE = {"await-common": {"world": 20, "root": 91, "anchor": 4, "cite": []}}
W = {"witness": 0}
ROW = [10, 2, 0, 7, 9, 1, 3, 18]


class WitnessLanguageTests(unittest.TestCase):
    def setUp(self):
        self.kernel = NativeKernel()

    def test_binder_scope_checkpoint_and_custody(self):
        read = {"ask": {**ASK["ask"], "arg": W}}
        program = [HOLE, read, {"regraft": {"value": {"add": [W, {"field": [0, "answer"]}]},
                                            "cite": [0]}}]
        self.assertEqual(plan(program, [], 0, {}, self.kernel),
                         {"op": "await-common", "world": 20, "root": 91,
                          "anchor": 4, "cite": []})
        self.assertEqual(plan(program, [], 1, {}, self.kernel, witnesses=[9]),
                         {"op": "ask", **ASK["ask"], "arg": 9, "witness_reads": [0]})
        self.assertEqual(plan(program, [ROW], 2, {}, self.kernel, witnesses=[9]),
                         {"op": "regraft", "value": 27, "cite": [0], "witness_reads": [0]})
        self.assertEqual(witness_reads_at(program, 3), [])
        for sources in ([read], [ASK, read], [HOLE, {"regraft": {"value": {"field": [0, "answer"]}}}],
                        [HOLE, {"regraft": {"value": W, "cite": [0]}}],
                        [ASK, HOLE, {"regraft": {"value": {"field": [0, "answer"]}}}]):
            with self.subTest(program=sources), self.assertRaises(ValueError):
                instantiate(sources, {})
        for bindings in ([], [True], [None], [ROW], [9, 9]):
            with self.subTest(bindings=bindings), self.assertRaises(ValueError):
                plan(program, [], 1, {}, self.kernel, witnesses=bindings)
        self.assertEqual(plan([HOLE, ASK], [], 1, {}, self.kernel, witnesses=[None]),
                         {"op": "ask", **ASK["ask"]})

    def test_recipient_plants_and_opens_its_own_guarded_request(self):
        from contextlib import closing
        from runtime.resident import Store

        template = [{"stage": {"history": 71, "level": 0, "group": 9, "quantifier": "all",
                               "key": 12, "value": 0, "cite": []}},
                    {"await-common": {"world": {"param": "peer"}, "root": {"param": "registry"},
                                      "anchor": 4, "cite": []}}, {"regraft": {"value": W}}]
        with closing(Store(":memory:", 30, self.kernel)) as maker:
            maker.turn({"op": "start", "branch": 1, "program": [
                {"emit": {"program": template, "bind": {"peer": 20}, "cite": []}}]})
            gift = maker.turn({"op": "tick", "branch": 1})["form"]

        with closing(Store(":memory:", 10, self.kernel)) as receiver:
            receiver.turn({"op": "publish-history", "root": 71, "edges": [],
                           "events": [{"id": 4, "group": 9, "time": 0, "site": 0,
                                       "demand": [7, 9, 1, 3, 18], "accepts": [15, 18]}]})
            receiver.turn({"op": "plant", "branch": 8, "form": gift})
            receiver.turn({"op": "grant", "branch": 8, "key": 12})
            self.assertEqual(receiver.turn({"op": "tick", "branch": 8})["op"], "stage")
            self.assertEqual(receiver.turn({"op": "tick", "branch": 8}),
                             {"op": "need", "params": ["registry"]})
            receiver.turn({"op": "fill", "branch": 8, "bindings": {"registry": 91}})
            pending = receiver.turn({"op": "tick", "branch": 8})
            self.assertEqual(pending["op"], "ask-witness")
            question = pending["question"]
            self.assertEqual([question[k] for k in ("caller", "branch", "world", "root")],
                             [10, 8, 20, 91])

    def test_rank_preserves_separate_event_statement_and_witness_inputs(self):
        rank = {"if": [{"eq": [W, {"event": "site"}]}, {"field": [0, "answer"]},
                       {"witness": 1}]}
        code = [ASK, HOLE, HOLE, {"refoliate": {"target": 1, "level": W, "rank": rank, "cite": [0]}}]
        self.assertEqual(witness_reads_at(code, 3), [0, 1])
        step = plan(code, [ROW], 3, {}, self.kernel, witnesses=[8, 7])
        self.assertEqual(step["witness_reads"], [0, 1])
        self.assertEqual(step["level"], 8)
        for site, wanted in [(8, 18), (7, 7)]:
            event = [14, 1, site, 4, 2, 9, 1, 2]
            self.assertEqual(self.kernel.evaluate([ROW, event], step["rank"]), wanted)

    def test_witnesses_across_specialization_and_quotes(self):
        service = {"await-common": {"world": 20, "root": {"param": "law"},
                                    "anchor": {"field": [0, "arg"]}, "cite": [0]}}
        template = [ASK, service, {"regraft": {"value": W}}]
        donor = [HOLE, {"emit": {"program": template, "bind": {"law": W}, "cite": []}}]
        gift = plan(donor, [], 1, {}, self.kernel, witnesses=[80])
        self.assertEqual(gift["witness_reads"], [0])
        program = read_form(gift["form"])
        self.assertEqual(program[1]["await-common"]["root"], 80)
        # Replacing an earlier read shifts statement indices, leaving the
        # nested program's *own* witness binder intact.
        revised = read_form(refine_read(gift["form"], 0, [ASK, ASK]))
        self.assertEqual(revised[2]["await-common"]["anchor"], {"field": [1, "arg"]})
        self.assertEqual(revised[3], {"regraft": {"value": W}})
        edits = [{"pc": 3, "operand": "value", "name": "chosen", "path": []}]
        self.assertEqual(instantiate(read_form(quote_form(revised, edits)), {"chosen": W}), revised)
        with self.assertRaisesRegex(ValueError, "witness index"):
            instantiate([HOLE, {"emit": {"program": [{"regraft": {"value": W}}],
                                         "bind": {}, "cite": []}}], {})


if __name__ == "__main__":
    unittest.main()
