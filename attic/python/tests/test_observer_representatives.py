import unittest

from runtime.observer_representatives import missing


class ObserverRepresentatives(unittest.TestCase):
    def test_covered_occurrence_pays_a_whole_reading_class(self):
        readings = [(8, 4), (7, 0), (1, 9), (2, 4), (6, 9), (3, 0)]
        self.assertEqual(missing(iter(readings), [2]), [
            {"reading": 0, "positions": [7, 3]},
            {"reading": 9, "positions": [1, 6]},
        ])

    def test_only_authorized_positions_contribute(self):
        self.assertEqual(missing([(4, 12), (7, 12)], [12]), [
            {"reading": 12, "positions": [4, 7]},
        ])

    def test_empty_residuals(self):
        self.assertEqual(missing([], []), [])
        self.assertEqual(missing([(9, 3), (4, 3)], [9, 4]), [])


if __name__ == "__main__":
    unittest.main()
