"""Resident clock code, its two input scopes, and the checked cuts it produces."""

from contextlib import closing
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.forms import quote_form, read_form
from runtime.language import NativeKernel, instantiate, plan, reads_at
from runtime.refine import refine_read
from runtime.resident import Store


READ = {"ask": {"world": 20, "root": 12, "method": 3, "arg": 8}}


def observe(rank, cite=()):
    return {"refoliate": {"target": 42, "level": 1, "rank": rank, "cite": list(cite)}}


def field(n, name="answer"):
    return {"field": [n, name]}


class ClockSourceTests(unittest.TestCase):
    def test_synthetic_event_is_in_scope_only_inside_rank(self):
        open_clock = observe({"param": "offset"})
        self.assertEqual(instantiate([open_clock], {"offset": {"event": "previous"}}),
                         [observe({"event": "previous"})])
        bad = [
            [observe(field(0))],                     # Zero bound statements.
            [READ, observe(field(1), [0])],          # Synthetic row index.
            [READ, observe({"event": "id"}, [1])],   # Synthetic row citation.
            [READ, observe(field(0))],               # Uncited evidence input.
            [observe({"event": "undeclared"})],
            [{"ask": {**READ["ask"], "arg": {"event": "previous"}}}],
            [{"refoliate": {**open_clock["refoliate"], "target": {"event": "id"}}}],
        ]
        for source in bad:
            with self.subTest(source=source), self.assertRaises(ValueError):
                instantiate(source, {})

    def test_emission_and_refinement_preserve_binders(self):
        kernel = NativeKernel()
        template = [READ, observe({"add": [{"event": "previous"}, field(0)]}, [0])]
        donor = [READ, {"emit": {"program": template, "bind": {}, "cite": []}}]
        donor_row = [1, 2, 0, 20, 12, 3, 8, 99]
        form = plan(donor, [donor_row], 1, {}, kernel)["form"]
        self.assertEqual(read_form(form), template)

        # The inserted read shifts the old statement reference. Previous
        # rank is a property of the recipient's event, at any statement depth.
        refined = read_form(refine_read(form, 0, [READ, READ]))
        self.assertEqual(refined[-1], observe({"add": [{"event": "previous"}, field(1)]}, [1]))
        self.assertEqual(reads_at(refined, 2), [1])
        quoted = quote_form(refined, [{"pc": 2, "operand": "rank", "path": [0], "name": "basis"}])
        restored = instantiate(read_form(quoted), {"basis": {"event": "previous"}})
        self.assertEqual(restored, refined)

        second = [1, 2, 1, 20, 12, 3, 8, 11]
        step = plan(restored, [donor_row, second], 2, {}, kernel)
        synthetic = [103, 4, 2, 7, 13, 5, 0, 1]
        self.assertEqual(kernel.evaluate([donor_row, second, synthetic], step["rank"]), 24)

    def test_event_primitive_fields_have_distinct_projections(self):
        kernel = NativeKernel()
        names = ("id", "time", "site", "group", "previous", "root", "method", "arg")
        observed = []
        row = list(range(11, 19))
        for name in names:
            step = plan([observe({"event": name})], [], 0, {}, kernel)
            observed.append(kernel.evaluate([row], step["rank"]))
        self.assertEqual(observed, row)

    def test_refining_a_read_preserves_the_quantifier_on_its_dependent_stage(self):
        for quantifier, view in (("all", "cut"), ("any", "leaf")):
            stage = {"stage": {"history": 19, "level": 1, "group": 5, "quantifier": quantifier,
                               "view": view, "key": 9, "value": field(0), "cite": [0]}}
            source = [READ, stage, {"regraft": {}}]
            refined = read_form(refine_read(quote_form(source, []), 0, [READ, READ]))
            expected = {**stage["stage"], "value": field(1), "cite": [1]}
            self.assertEqual(refined[-2:], [{"stage": expected}, {"regraft": {}}])
        with self.assertRaises(ValueError):
            instantiate([READ, {"stage": {**stage["stage"], "view": "latest"}}], {})
        clock = observe({"event": "site"})
        clock["refoliate"]["history"] = field(0, "root")
        with self.assertRaises(ValueError):
            instantiate([READ, clock], {})

    def test_issued_answer_and_previous_foliation_generate_incomparable_cuts(self):
        from runtime.foliation import clock_cut, rerank

        kernel = NativeKernel()
        q = [10, 42, 0, 20, 12, 3, 8]
        with closing(Store(":memory:", 20, kernel)) as lab:
            lab.turn({"op": "publish", "root": 12, "entries": [[3, 8, 2]]})
            statement = lab.turn({"op": "answer", "question": q})
        self.assertTrue(kernel.admits(q, statement))

        rank = {"if": [{"eq": [{"event": "site"}, 7]},
                       {"add": [{"event": "previous"}, field(0)]}, {"event": "time"}]}
        step = plan([READ, observe(rank, [0])], [statement], 1, {}, kernel)
        events = [{"id": i, "time": t, "site": s, "group": 50, "demand": [20, 12, 3, i, 1]}
                  for i, t, s in [(17, 0, 9), (23, 1, 7), (29, 1, 8)]]
        previous = [[17, 0], [23, 1], [29, 3]]
        edges = [[17, 23], [17, 29]]
        self.assertEqual(clock_cut(kernel, 1, previous, edges), [17, 23])
        ranks, cut = rerank(kernel, step["rank"], [statement], events, previous, 1, edges)
        self.assertEqual(ranks, [[17, 0], [23, 3], [29, 1]])
        self.assertEqual(cut, [17, 29])

        # A descendant can add vertices. An existing vertex retains its last
        # observer rank while a new one starts in the publisher's clock.
        next_step = observe({"event": "previous"}, [0])
        next_step["refoliate"]["history"] = field(0, "root")
        proposed = plan([READ, next_step], [statement], 1, {}, kernel)
        self.assertEqual(proposed["history"], 12)
        new_event = {"id": 31, "time": 1, "site": 7, "group": 50, "demand": [20, 12, 3, 31, 1]}
        later, next_cut = rerank(kernel, proposed["rank"], [statement], events + [new_event],
                                ranks, 1, edges + [[17, 31]])
        self.assertEqual(later, ranks + [[31, 1]])
        self.assertEqual(next_cut, [17, 29, 31])

        # Equal rank is invalid along a causal edge, including when that
        # edge happens to lie entirely outside the selected cut.
        bad = plan([observe(9)], [], 0, {}, kernel)
        with self.assertRaises(ValueError):
            rerank(kernel, bad["rank"], [], events, previous, 1, edges)


if __name__ == "__main__":
    unittest.main()
