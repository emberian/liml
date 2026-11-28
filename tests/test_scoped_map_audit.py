from copy import deepcopy
import unittest

from candle import common, obstruction
from runtime.scoped_map_audit import classify


class MapDiagnosis(unittest.TestCase):
    def test_repairable_positions_and_absent_alternative_are_distinct(self):
        self.assertEqual(classify([7, 88], [88, 7, 7], [0, 1]),
                         {"status": "repairable-map", "positions": [1, 0]})
        self.assertEqual(classify([7, 88], [88, 7, 7], [2, 0]),
                         {"status": "admissible-map", "positions": [2, 0]})
        self.assertEqual(classify([7, 88], [88], [0, 0]),
                         {"status": "no-total-map", "source_position": 0, "alternative": 7})

    @unittest.skipUnless(common.configured(), "requires the real Candle verifier")
    def test_bit_witness_is_bound_to_the_sequent_and_cut(self):
        args = ([54, 3, 71], [7, 88], [88, 1])
        proof = obstruction.prove(*args, 0)
        self.assertEqual(obstruction.verify(*args, proof), proof["event_sha256"])
        with self.assertRaisesRegex(ValueError, "another cut"):
            obstruction.verify([54, 3, 72], *args[1:], proof)
        with self.assertRaisesRegex(ValueError, "destination occurrence"):
            obstruction.verify(args[0], args[1], [7, 88], proof)
        # Both words have 1 in their units bit. This is a well-shaped but false proof step.
        damaged = deepcopy(proof)
        damaged["separating_bits"][1] = 6
        with self.assertRaisesRegex(ValueError, "Candle witness proof rejected"):
            obstruction.verify(*args, damaged)
        empty = obstruction.prove([54, 3], [9], [], 0)
        self.assertEqual(empty["separating_bits"], [])
