"""Check adversary directions, minimax thresholds, and sparse-world framing."""
from itertools import product
import unittest

from runtime.observation_plan_lower import lower_evidence
from runtime.observation_strategy import synthesize_partial


class ObservationLowerBound(unittest.TestCase):
    def check_receipt(self, width, rows, present, depth, certificate):
        # Read the certificate as an opponent who must reply to *every* legal
        # first query. Every emitted row must be reached by at least one such path.
        masks = {(d, tuple(worlds)): mask for d, mask, *worlds in certificate}
        self.assertEqual(len(masks), len(certificate))
        pending = [(depth - 1, tuple(present))] if depth else []
        reached = set()
        while pending:
            key = pending.pop()
            if key in reached:
                continue
            d, worlds = key
            self.assertTrue(worlds)
            candidates = [set(rows[w]) for w in worlds]
            self.assertTrue(any(candidates))
            self.assertFalse(set.intersection(*candidates))
            if d == 0:
                continue
            reached.add(key)
            mask = masks[key]
            columns = set()
            for k in range(width):
                sides = {w >> k & 1 for w in worlds}
                if len(sides) == 2:
                    columns.add(k)
                    child = tuple(w for w in worlds if (w >> k & 1) == (mask >> k & 1))
                    pending.append((d - 1, child))
            self.assertEqual(mask & ~sum(1 << k for k in columns), 0)
        self.assertEqual(reached, set(masks))

    def test_all_two_bit_partial_relations_against_minimax_solver(self):
        for outcomes in product((None, [], [2], [9], [2, 9]), repeat=4):
            rows = [row or [] for row in outcomes]
            present = [w for w, row in enumerate(outcomes) if row is not None]
            optimum = synthesize_partial([17, 400], outcomes)["depth"]
            with self.subTest(outcomes=outcomes):
                for bound in range(optimum + 1):
                    cert = lower_evidence(2, rows, present, bound)
                    self.check_receipt(2, rows, present, bound, cert)
                with self.assertRaises(ValueError):
                    lower_evidence(2, rows, present, optimum + 1)

    def test_all_true_corner_requires_positive_answers_and_shares_subgames(self):
        rows = [[] for _ in range(15)] + [[99]]
        present = list(range(16))
        cert = lower_evidence(4, rows, present, 4)
        self.assertEqual(cert[0], [3, 15, *present])
        # The same pair of positive answers is reachable in both query orders.
        self.assertEqual([len([node for node in cert if node[0] == d]) for d in (3, 2, 1)], [1, 4, 6])
        self.check_receipt(4, rows, present, 4, cert)

    def test_rows_are_extensional_and_a_missing_world_is_not_a_refusal(self):
        rows = [[9, 4, 4], [], [4], []]
        for support in ([0, 2], [1, 3], []):
            self.assertEqual(lower_evidence(2, rows, support, 0), [])
            with self.assertRaises(ValueError):
                lower_evidence(2, rows, support, 1)
        self.assertEqual(lower_evidence(2, rows, [0, 1, 2], 1), [])

    def test_invalid_table_and_support_rejected_even_for_trivial_bound(self):
        for width, rows, present, depth in (
            (True, [[], []], [], 0), (1, [[]], [], 0), (10**9, [[], []], [], 0),
            (0, [None], [], 0), (0, [[False]], [], 0), (0, [[-1]], [0], 0),
            (1, [[], []], [0, 0], 0), (1, [[], []], [1, 0], 0),
            (1, [[], []], [2], 0), (0, [[]], [False], 0), (0, [[]], [], -1),
        ):
            with self.subTest(width=width, rows=rows, present=present, depth=depth), self.assertRaises(ValueError):
                lower_evidence(width, rows, present, depth)


if __name__ == "__main__":
    unittest.main()
