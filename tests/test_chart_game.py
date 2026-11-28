"""Losing ranks and proofs run under the actual generator, including its inverse."""
import unittest

from runtime.chart_game import analyze, check_loss_report


class ChartGames(unittest.TestCase):
    def test_opp_can_refuse_after_two_successful_looking_commits(self):
        def move(*succ):
            return [True, list(succ)]
        states = [[3, True, [move(1), move(2)]], [3, True, [move(2)]],
                  [2, True, [move(3), move(4)]], [1, True, []], [0, True, []]]
        out = analyze(states, [])
        self.assertEqual(out["winning"], [3])
        self.assertEqual(out["ranks"], [[0, 4], [1, 3], [2, 2], [4, 1]])
        self.assertEqual([r["successor"] for r in out["losses"][0]["reasons"]], [1, 2])

    def test_equivariant_choice_can_reverse_local_ordinals(self):
        node = [3, True, [[True, [2]], [True, [2]]]]
        charts = [[[0, 1, [1, 0]], [2, 2, []]]]
        states = [node, node, [1, True, []]]
        out = analyze(states, charts)
        self.assertEqual(out["policy"], [[0, 0], [1, 1]])
        out = analyze(states, charts + [[[0, 1, [0, 1]], [2, 2, []]]])
        self.assertEqual(out["winning"], [2])
        self.assertTrue(check_loss_report(states, charts + [[[0, 1, [0, 1]], [2, 2, []]]], out))
        for loss in out["losses"]:
            for reason in loss["reasons"]:
                self.assertEqual(len(reason["word"]), 2)
                self.assertNotEqual(reason["action"], reason["moves_to"])

        out["losses"][0]["reasons"][0]["word"] = [1, -1]
        self.assertFalse(check_loss_report(states, charts + [[[0, 1, [0, 1]], [2, 2, []]]], out))

    def test_chart_checks_actual_consent_and_all_successors(self):
        states = [[3, True, [[True, [1, 2]], [False, [1, 2]]]], [1, True, []], [1, True, []]]
        with self.assertRaises(ValueError):
            analyze(states, [[[0, 0, [1, 0]], [1, 1, []], [2, 2, []]]])
        with self.assertRaises(ValueError):
            analyze(states, [[[0, 0, [0, 1]], [1, 1, []]]])
