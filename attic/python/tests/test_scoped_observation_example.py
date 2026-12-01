"""A cold recipient reconstructs native survey observations and replays their Candle proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from candle import common
from examples.scoped_observation import run


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class ScopedObservationExample(unittest.TestCase):
    def test_renumbering_and_an_epoch_sensitive_reading_at_one_parked_return(self):
        with TemporaryDirectory() as directory:
            report = run(Path(directory))
        preserved, changed = (report["readouts"][name] for name in ("renumbered", "epoch-priced"))
        self.assertEqual(preserved["before"], [[7, 9], [88, 96]])
        self.assertEqual(preserved["after"], [[1, 9], [88, 96]])
        self.assertEqual((preserved["added"], preserved["lost"]), ([], []))
        self.assertEqual(changed["before"], preserved["before"])
        self.assertEqual(changed["after"], [[1, 10], [88, 96]])
        self.assertEqual((changed["added"], changed["lost"]), ([10], [9]))
        for result in (preserved, changed):
            self.assertEqual((result["source_epoch"], result["destination_epoch"]), (0, 1))
            self.assertEqual(result["verified"], result["certificate"])
        self.assertNotEqual(preserved["certificate"], changed["certificate"])
