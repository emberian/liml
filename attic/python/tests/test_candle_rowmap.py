"""Case reindexing transforms actual Candle proofs and preserves the chosen positions."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from candle import common, rowmap, transport


@unittest.skipUnless(common.configured(), "requires the real Candle prover")
class CandleRowMap(unittest.TestCase):
    def test_change_of_cases_composes_at_the_receiver(self):
        old = {"scope": [71], "cases": [[41, [1, 88, 1]]]}
        mid = {"scope": [72], "cases": [[61, [88, 9, 1, 1]], [62, [1, 88]]]}
        final = {"scope": [73], "cases": [[79, [9, 1, 88, 1]]]}
        archived = dict(claim=old, proof=common.prove(**old, witness=88))
        split = transport.compose(mid, 88, [archived], row_maps=[[0, 0, [3, 0, 2]], [0, 0, [0, 1, 0]]])
        self.assertEqual(split["profile"], rowmap.PROFILE)
        selected = [[0, 0, [2, 0, 3, 1]]]
        carried = {"claim": mid, "proof": split}
        staged = transport.compose(final, 88, [carried], row_maps=selected)
        with patch.object(transport, "HISTORY_NODES", 1):
            compacted = transport.compose(final, 88, [carried], row_maps=selected)
        direct = transport.compose(final, 88, [archived], row_maps=[[0, 0, [1, 2, 3]]])
        self.assertEqual(compacted, direct)
        self.assertNotEqual(staged["nodes"], direct["nodes"])
        self.assertEqual(common.verify(**final, witness=88, certificate=staged),
                         common.prove(**final, witness=88)["event_sha256"])
        self.assertEqual(staged["event_sha256"], direct["event_sha256"])
        # An exact projection can cite an earlier nontrivial reindexing.
        later = dict(final, scope=[74])
        exact = transport.compose(later, 88, [dict(claim=final, proof=direct)])
        self.assertEqual(common.verify(**later, witness=88, certificate=exact), exact["event_sha256"])
        # The ordinary exact-row format cannot smuggle in structural maps.
        with self.assertRaisesRegex(ValueError, "row-map profile"):
            common.verify(**mid, witness=88, certificate=dict(split, profile=transport.PROFILE))
        damaged = deepcopy(staged)
        damaged["nodes"][-1]["from"][0][2][0] = 0
        with self.assertRaisesRegex(ValueError, "preserve every"):
            common.verify(**final, witness=88, certificate=damaged)

    def test_overlap_at_the_bound_witness_is_insufficient_for_a_row_map(self):
        with self.assertRaisesRegex(ValueError, "preserve every"):
            rowmap.positions([7, 4], [7], [0, 0])
