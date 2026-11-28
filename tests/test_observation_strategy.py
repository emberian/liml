from itertools import product
import unittest

from runtime.observation_strategy import synthesize, synthesize_partial


def reference(atoms, outcomes, worlds, unread):
    """Enumerate legal first moves using direct sets of original world indices."""
    rows = [set(outcomes[w]) for w in worlds]
    if not rows or set.intersection(*rows) or not any(rows):
        return 0, None
    costs = []
    for i in unread:
        cut = [[w for w in worlds if (w >> i) & 1 == bit] for bit in (0, 1)]
        if not all(cut):
            continue
        rest = unread - {i}
        costs.append((1 + max(reference(atoms, outcomes, ws, rest)[0] for ws in cut), atoms[i]))
    return min(costs)


class ObservationStrategy(unittest.TestCase):
    def check_plan(self, atoms, outcomes, *, partial=False):
        report = (synthesize_partial if partial else synthesize)(atoms, outcomes)
        nodes = report["nodes"]
        visited = set()
        live = [w for w, row in enumerate(outcomes) if row is not None]
        rows = {w: set(outcomes[w]) for w in live}
        if partial:
            self.assertEqual(report["inhabited"], bool(live))
        self.assertEqual(report["uniform"], sorted(set.intersection(*rows.values())) if live else [])
        self.assertEqual(report["possible"], sorted(set().union(*rows.values())))
        self.assertEqual(report["worldwise"], all(rows.values()))

        def check(idx, worlds, unread):
            visited.add(idx)
            expected_depth, expected_atom = reference(atoms, outcomes, worlds, unread)
            node = nodes[idx]
            if "ranks" in node:
                self.assertIsNone(expected_atom)
                expected = sorted(set.intersection(*(rows[w] for w in worlds))) if worlds else []
                self.assertEqual(node["ranks"], expected)
                if not node["ranks"]:
                    self.assertFalse(any(rows[w] for w in worlds))
                return 0
            self.assertEqual(node["ask"], expected_atom)
            i = atoms.index(node["ask"])
            self.assertIn(i, unread)
            depths = []
            for bit, edge in enumerate(("no", "yes")):
                child = node[edge]
                self.assertIn(child, range(idx))
                depths.append(check(child, [w for w in worlds if (w >> i) & 1 == bit], unread - {i}))
            self.assertEqual(1 + max(depths), expected_depth)
            return expected_depth

        depth = check(report["root"], live, set(range(len(atoms))))
        self.assertEqual(depth, report["depth"])
        self.assertEqual(visited, set(range(len(nodes))))
        return report

    def test_all_two_bit_two_rank_relations(self):
        # Includes infeasible worlds, competing witnesses, and partial agreement.
        for table in product(([], [3], [12], [3, 12]), repeat=4):
            with self.subTest(table=table):
                self.check_plan([10, 40], list(table))

    def test_one_uniform_rank_can_cover_different_admissions(self):
        report = self.check_plan([12], [[3, 40, 41], [40, 41, 70]])
        self.assertEqual(report["nodes"], [{"ranks": [40, 41]}])

    def test_branch_dependent_questions_and_least_tie(self):
        # The last atom chooses which of two different source questions matters.
        atoms = [14, 20, 99]
        rows = [[(w >> 1) & 1 if w & 4 else w & 1] for w in range(8)]
        result = self.check_plan(atoms, rows)
        root = result["nodes"][result["root"]]
        self.assertEqual((result["depth"], root["ask"]), (2, 99))
        self.assertEqual(result["nodes"][root["no"]]["ask"], 14)
        self.assertEqual(result["nodes"][root["yes"]]["ask"], 20)
        parity = self.check_plan(atoms, [[w.bit_count() % 2] for w in range(8)])
        self.assertEqual((parity["depth"], parity["nodes"][parity["root"]]["ask"]), (3, 14))
        self.assertEqual(len(parity["nodes"]), 7)

    def test_irrelevant_atoms_and_partial_failure(self):
        atoms = [2, 4, 8, 15, 16, 23, 42, 60, 75, 81, 107, 110]
        report = synthesize(atoms, [[5, 11] if w & 2048 else [] for w in range(4096)])
        self.assertEqual(report, {"nodes": [{"ranks": []}, {"ranks": [5, 11]},
                                           {"ask": 110, "no": 0, "yes": 1}],
                                  "root": 2, "depth": 1, "possible": [5, 11],
                                  "uniform": [], "worldwise": False})

    def test_zero_atoms_and_malformed_tables(self):
        for row in ([], [2, 10, 10]):
            result = self.check_plan([], [row])
            self.assertEqual(result["depth"], 0)
        for atoms, rows in (([1, 1], [[], [], [], []]), ([True], [[], []]), ([2, 1], [[]] * 4),
                            ([4], [[]]), ([], [[3, 2]]), ([], [[-1]]), ([], [[False]])):
            with self.subTest(atoms=atoms, rows=rows), self.assertRaises(ValueError):
                synthesize(atoms, rows)

    def test_all_two_bit_partial_relations(self):
        for table in product((None, [], [3], [12], [3, 12]), repeat=4):
            with self.subTest(table=table):
                result = self.check_plan([10, 40], list(table), partial=True)
                if None not in table:
                    self.assertEqual(result, dict(synthesize([10, 40], table), inhabited=True))

    def test_paid_history_and_impossible_worlds(self):
        vacant = synthesize_partial([], [None])
        refused = synthesize_partial([], [[]])
        self.assertEqual(vacant, {"nodes": [{"ranks": []}], "root": 0, "depth": 0,
                                  "possible": [], "uniform": [], "worldwise": True, "inhabited": False})
        self.assertEqual(refused, dict(vacant, worldwise=False, inhabited=True))
        with self.assertRaises(ValueError):
            synthesize([], [None])

        # Only (True,False) and (True,True) survived the prior source receipts.
        report = self.check_plan([7, 9], [None, [11], None, []], partial=True)
        self.assertEqual(report["nodes"], [{"ranks": [11]}, {"ranks": []},
                                           {"ask": 9, "no": 0, "yes": 1}])

        # On a diagonal, the smaller fact also determines the second one.
        diagonal = self.check_plan([5, 13], [[6], None, None, [90]], partial=True)
        self.assertEqual(diagonal["nodes"][diagonal["root"]]["ask"], 5)
        self.assertEqual(diagonal["depth"], 1)
