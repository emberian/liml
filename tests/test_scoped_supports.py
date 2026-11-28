"""Alternative supports of a scoped proof and the identity of its residual question."""
from itertools import combinations, product
import unittest

from cake.replay import native_worker
from runtime import scoped_ground_candle as planner, scoped_supports as supports
from runtime.language import NativeKernel
from runtime.vat import Refused


def bank(keys=(), fresh=()):
    return {"origins": list(keys), "fresh": list(fresh)}


def row(label, *keys, fresh=False):
    return {"label": label, "origins": list(keys), "can_request": fresh}


class ScopedSupportMenus(unittest.TestCase):
    def test_growing_case_needs_one_of_three_old_routes_and_one_new_proof(self):
        menu = {"cases": [row(41, "a", "b", fresh=True), row(53, fresh=True)]}
        self.assertEqual(supports.assess(menu, bank(fresh=[53])), {"covered": False, "remaining": [41]})
        self.assertCountEqual(list(supports.minimal_extensions(menu, bank())),
                              [bank("a", [53]), bank("b", [53]), bank(fresh=[41, 53])])
        self.assertEqual(list(supports.minimal_extensions(menu, bank("b"))), [bank(fresh=[53])])
        self.assertEqual(list(supports.minimal_extensions(menu, bank("b", [53]))), [bank()])
        self.assertEqual(list(supports.minimal_extensions({"cases": [row(53)]}, bank())), [])

    def test_shared_sources_and_partial_banks_agree_with_the_definition(self):
        keys = "abc"
        subsets = [frozenset(t) for n in range(4) for t in combinations(keys, n)]
        # All three-clause formulae over three sources, including omissions and repetitions.
        for clauses in product(subsets, repeat=3):
            menu = {"cases": [row(i, *sorted(c)) for i, c in enumerate(clauses)]}
            for held in subsets:
                if not held <= frozenset.union(*clauses):
                    continue
                extensions = [s for s in subsets if not held & s and all(c & (held | s) for c in clauses)]
                expected = {s for s in extensions if not any(t < s for t in extensions)}
                answers = list(supports.minimal_extensions(menu, bank(sorted(held))))
                self.assertEqual({frozenset(b["origins"]) for b in answers}, expected)
                self.assertEqual(len(answers), len(expected))

    def test_rejects_substituted_and_duplicated_choice(self):
        menu = {"cases": [row(11, "old", fresh=True)]}
        for value in [bank(["other"]), bank(["old", "old"]), bank(fresh=[False]), bank(fresh=[22])]:
            with self.assertRaises(Refused):
                supports.assess(menu, value)

    def test_native_funding_gate_matches_the_real_receipt_clauses(self):
        kernel = NativeKernel(native_worker())
        menu = {"offers": [{"id": "r"}, {"id": "s"}],
                "cases": [row(0, "r", "s", fresh=True), row(1, "s"), row(2, fresh=True)]}
        for enabled in product((False, True), repeat=4):
            selected = bank([key for key, yes in zip("rs", enabled[:2]) if yes],
                            [label for label, yes in zip((0, 2), enabled[2:]) if yes])
            cells, tape = supports.funding_tape(menu, selected)
            size = len(cells)
            self.assertEqual(len(tape), 2 + 5 * 3 + (5 + 9 * size) * 5)
            self.assertEqual(kernel.evaluate(cells, tape), int(supports.assess(menu, selected)["covered"]))

    def test_explicit_ask_binds_proof_identity_even_when_event_is_equal(self):
        target = {"claim": {"scope": [54, 1, 11, 2, 1, 19, 3, 0, 0, 88, *([1] * 8)],
                            "cases": [[41, [88, 88]], [53, [88]]]}}
        def source(position):
            return {"claim": target["claim"], "proof": {"profile": "common-v1", "event_sha256": "a" * 64,
                                                       "picks": [position, 0]}}
        a, b = [source(0)], [source(1)]
        legacy = planner.delta_scope(target, a)
        self.assertEqual(legacy, planner.delta_scope(target, b))
        chosen = planner.delta_scope(target, a, pin_proofs=True)
        self.assertNotEqual(legacy, chosen)
        self.assertNotEqual(chosen, planner.delta_scope(target, b, pin_proofs=True))
