"""A resumed resident reads proof history at a duplicate occurrence before making its next request."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from candle import common
from examples import scoped_itinerary as flight


class ScopedItinerary(unittest.TestCase):
    def test_a_ground_fact_alone_satisfies_the_family_without_a_candle_itinerary(self):
        with TemporaryDirectory() as directory:
            self.assertIs(flight.raw_ground(Path(directory)), False)

    @unittest.skipUnless(common.configured(), "requires the real Candle verifier")
    def test_middle_choice_changes_the_next_measurement_at_one_normalized_theorem(self):
        with TemporaryDirectory() as directory:
            result = flight.run(Path(directory))
        self.assert_flights(result)

    def assert_flights(self, result):
        left, right = result["trips"]
        self.assertEqual([left["choices"], right["choices"]], [[0, 0, 0], [0, 1, 0]])
        self.assertEqual([trip["composite"] for trip in (left, right)], [[0, 1], [0, 1]])
        self.assertEqual(left["clearance_row"], right["clearance_row"])
        self.assertEqual(left["next_question"][:-1], right["next_question"][:-1])
        self.assertEqual([left["next_question"][-1], right["next_question"][-1]], [88, 89])
        self.assertEqual([left["reading"], right["reading"]], [89, 90])
        self.assertEqual(left["edited"], {"next": "done", "question": None, "result": [[0, [0, 0]], 88]})
        self.assertEqual(right["edited"], {"next": "asked", "question": right["next_question"],
                                         "result": [[0, [1, 0]], 90]})
        for trip in (left, right):
            self.assertEqual(trip["cases"], [[41, [88, 88]]])
            self.assertEqual(trip["witness"], 88)
            self.assertEqual(trip["comparison_event"], result["original_event"])
        self.assertNotEqual(left["scoped_event"], right["scoped_event"])
