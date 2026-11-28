"""Certificate replay and malformed finite menus, using synthetic rows and the real expression VM."""
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.joint_occurrence_controller import continuations
from runtime import scoped_observation_join
from runtime.joint_occurrence_controller import JoinedOccurrences
from runtime.language import NativeKernel


def action(axis, default, *cases):
    return {"axis": axis, "default": default, "cases": list(cases)}


class ControllerTest(unittest.TestCase):
    def setUp(self):
        self.readings = {"seal": {"world": 4, "branch": 2, "root": 9}, "observation": {
            "arity": 2, "old_pairs": [[7, [0, 0]], [7, [1, 1]]],
            "new_pairs": [[1, [0, 1]], [7, [1, 0]]]}}
        self.store = SimpleNamespace(kernel=NativeKernel(native_worker()))
        with patch.object(scoped_observation_join, "verify_publication", return_value="checked") as verifier:
            self.product = JoinedOccurrences(self.store, self.readings)
            verifier.assert_called_once()

    def test_cycle_masks_a_real_difference_until_a_reached_answer_enables_it(self):
        results = continuations(self.product)
        self.assertEqual(results["watch"]["closed"], [0])
        self.assertEqual(results["survey"]["prefix"], [[0, 0]])
        self.assertEqual(results["survey"]["split"], {"control": 1, "axis": 1, "replies": [0, 1]})
        self.assertEqual(results["route"]["prefix"], [[0, 0]])
        self.assertEqual(results["route"]["split"], {"control": 1, "stop": [7, 1]})

    def test_stop_on_second_branch_costs_one_probe_less_than_first_branch_reading(self):
        joined = dict(self.readings, observation={
            "arity": 3, "old_pairs": [[7, [4, 5, 0]]], "new_pairs": [[1, [4, 5, 1]]]})
        with patch.object(scoped_observation_join, "verify_publication", return_value="checked"):
            product = JoinedOccurrences(self.store, joined)
        stop = {"return": {"if": [{"eq": [{"param": "control"}, 2]}, {"param": "candidate"}, 0]}}
        menu = {"start": 0, "states": [[action(0, 1), action(1, 2)], [action(2, 1)], []],
                "stops": {"old": stop, "new": stop}}
        checker = product.controller(menu, 0, 0)
        report = checker.analyze()
        self.assertEqual(report["prefix"], [[1, 5]])
        self.assertEqual(report["split"], {"control": 2, "stop": [7, 1]})
        self.assertTrue(checker.verify(report))
        # The sibling's two-probe witness is valid as well.
        self.assertTrue(checker.verify(dict(report, prefix=[[0, 4]],
                                            split={"control": 1, "axis": 2, "replies": [0, 1]})))

    def test_positive_replay_checks_every_edge_and_terminal_in_the_submitted_set(self):
        menu = {"start": 0, "states": [[action(0, 1)], [action(0, 0)], [action(1, 0)]]}
        checker = self.product.controller(menu, 0, 0)
        report = checker.analyze()
        self.assertEqual(report["closed"], [0, 1])
        for invalid in ([0], [], [0, 1, 2], [0, 0, 1], [True, 0], [0, 1, 3]):
            with self.subTest(controls=invalid), self.assertRaises(ValueError):
                checker.verify(dict(report, closed=invalid))
        other = self.product.controller(menu, 1, 0)
        with self.assertRaisesRegex(ValueError, "another cut"):
            other.verify(report)

    def test_negative_replay_rechecks_the_permitted_axis_reply_successor_and_observation(self):
        menu = {"start": 0, "states": [[action(0, 0, [0, 1])], [action(1, 1)]]}
        checker = self.product.controller(menu, 0, 0)
        report = checker.analyze()
        self.assertTrue(checker.verify(report))
        for prefix in ([], [[0, 1]], [[1, 0]], [[0, False]], [[0, 0], [1, 0]]):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                checker.verify(dict(report, prefix=prefix))
        for rewrite in ({"control": True}, {"axis": 0}, {"replies": [0, 0]}, {"unknown": 0}):
            with self.subTest(split=rewrite), self.assertRaises(ValueError):
                checker.verify(dict(report, split=dict(report["split"], **rewrite)))

    def test_duplicate_candidates_preserve_physical_positions_in_terminal_programs(self):
        position = {"return": {"param": "position"}}
        menu = {"start": 0, "states": [[]], "stops": {"old": position, "new": position}}
        self.assertEqual(self.product.controller(menu, 0, 1).analyze()["split"]["stop"], [0, 1])
        with self.assertRaises(ValueError):
            self.product.controller(menu, 0, 2)

    def test_malformed_menus_fail_even_when_the_bad_state_would_be_unreachable(self):
        for row in ([action(2, 0)], [action(0, 2)], [action(0, 0), action(0, 1)],
                    [action(1, 0, [1, 0], [1, 1])], [action(False, 0)], [action(1, 0, [1, 2])],
                    [action(1, 0, [1 << 64, 0])], [{"axis": 1, "cases": []}]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.product.controller({"start": 0, "states": [[], row]}, 0, 0)

    def test_product_opener_propagates_an_unverifiable_join(self):
        with patch.object(scoped_observation_join, "verify_publication", side_effect=ValueError("unanchored")):
            with self.assertRaisesRegex(ValueError, "unanchored"):
                JoinedOccurrences(self.store, self.readings)
