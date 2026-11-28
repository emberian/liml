"""A four-vat publication changes agreement while preserving both individual readings."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from candle import common
from examples.scoped_observation_join import run


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class ScopedObservationJoinExample(unittest.TestCase):
    def test_replayed_publication_detects_a_change_in_paired_readings(self):
        with TemporaryDirectory() as directory:
            report = run(Path(directory))
        self.assert_crossed_readings(report)

    def assert_crossed_readings(self, report):
        self.assertEqual(report["old"], [[0, 0], [1, 1]])
        self.assertEqual(report["new"], [[0, 1], [1, 0]])
        self.assertEqual(report["added"], [[0, 1], [1, 0]])
        self.assertEqual(report["lost"], [[0, 0], [1, 1]])
        self.assertEqual(report["marginals"], [[[], []], [[], []]])
        self.assertEqual(report["single_lifts"], [[[0], [1]], [[1], [0]]])
        self.assertEqual(report["choice"], [False, 0])
        first, second = report["rejected_origins"]
        self.assertNotEqual(first, second)
        self.assertTrue(all(left == right for left, right in report["old"]))
        self.assertTrue(all(left != right for left, right in report["new"]))
        self.assertEqual(report["verified"], report["certificate"])
