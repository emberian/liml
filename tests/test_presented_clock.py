"""Separating contextual equations and free choices on a growing clock."""
import itertools
import unittest

from runtime.presented_clock import PresentedClock, comparison, extension


class PresentedClockTest(unittest.TestCase):
    def test_substitution_in_a_program_detects_more_than_bare_equation_checks(self):
        gens = [[1, 0, 2], [0, 2, 1]]
        old = PresentedClock(3, gens, [])
        new = PresentedClock(3, gens, [[[1], []]])
        truth = [False, False, True]
        for pivot in range(3):
            self.assertEqual(truth[new.follow(pivot, [1])], truth[pivot])
        conflict = extension(old, new, [0, 1, 2], truth)
        self.assertEqual(conflict["status"], "new-conflict")
        self.assertTrue(new.verify(*conflict["images"], conflict["proof"]))
        self.assertTrue(any(c["suffix"] for c in conflict["proof"]))
        self.assertTrue(new.check_partition(new.certificate()))
        self.assertFalse(new.check_partition({"classes": [0, 0, 0], "edges": new.proof_rows[:1]}))
        self.assertFalse(new.check_partition({"classes": [0, 0, 2], "edges": new.proof_rows[:1]}))

    def test_every_solution_of_the_extension_is_a_choice_on_the_unrepresented_classes(self):
        before = PresentedClock(2, [[1, 0]], [[[1, 1], []]])
        for action, expected in (([1, 2, 3, 4, 5, 0], []), ([1, 0, 3, 4, 5, 2], [2, 3])):
            after = PresentedClock(6, [action], [[[1, 1], []]])
            result = extension(before, after, [0, 1], [False, True])
            self.assertEqual(result["free"], expected)
            fixed = dict(result["fixed"])
            for truth in itertools.product((False, True), repeat=6):
                respects = truth[:2] == (False, True) and all(truth[x] == truth[action[action[x]]] for x in range(6))
                generated = all(truth[x] == fixed.get(r, truth[r]) for x, r in enumerate(after.classes))
                self.assertEqual(respects, generated)
            self.assertTrue(after.check_partition(after.certificate()))
        nonsplit = PresentedClock(4, [[1, 2, 3, 0]], [[[1, 1], []]])
        defect = comparison(before, nonsplit, [0, 1], [[1]])
        self.assertEqual(defect["physical_square"]["position"], 1)
        self.assertIsNone(defect["observable_square"])
        self.assertFalse(any((2 * lift) % 4 == 0 for lift in (1, 3)))
        self.assertEqual([h for h in (1, 3, 5) if (2 * h) % 6 == 0], [3])
