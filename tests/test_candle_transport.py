"""A transported common witness proves the receiver's exact current sequent."""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from candle.transport import compose


@unittest.skipUnless(common.configured(), "requires the real Candle prover")
class CandleTransportTests(unittest.TestCase):
    witness = 7

    @classmethod
    def setUpClass(cls):
        old_row = [11, [7, 9]]
        new_row = [12, [9, 7]]
        cls.old = {"scope": [1], "cases": [old_row]}
        cls.regraded = {"scope": [2], "cases": [old_row]}
        cls.grown = {"scope": [3], "cases": [new_row, old_row]}
        cls.delta = {"scope": [3], "cases": [new_row]}

        def prove_leaf(claim):
            return {"claim": claim, "proof": common.prove(**claim, witness=cls.witness)}

        cls.archive = prove_leaf(cls.old)
        cls.addition = prove_leaf(cls.delta)
        cls.regrade_proof = compose(cls.regraded, cls.witness, [cls.archive])
        carried = {"claim": cls.regraded, "proof": cls.regrade_proof}
        cls.staged = compose(cls.grown, cls.witness, [carried, cls.addition],
                             source_for_case=[1, 0])
        cls.direct = compose(cls.grown, cls.witness, [cls.archive, cls.addition])

    def test_clock_transport_and_growth_have_the_current_kernel_event(self):
        self.assertEqual(self.regrade_proof["profile"], "common-transport-v1")
        self.assertNotEqual(self.regrade_proof["event_sha256"], self.archive["proof"]["event_sha256"])
        self.assertEqual(common.verify(**self.regraded, witness=self.witness,
                                       certificate=self.regrade_proof),
                         self.regrade_proof["event_sha256"])

        # Replay independently from the same bytes a receiver could deserialize.
        def replay(proof):
            return common.replay(**self.grown, witness=self.witness,
                                 certificate=json.loads(json.dumps(proof)))

        staged_event = replay(self.staged)
        self.assertEqual(staged_event, replay(self.direct))
        fresh = common.prove(**self.grown, witness=self.witness)
        self.assertEqual(hashlib.sha256(staged_event).hexdigest(), fresh["event_sha256"])

    def test_receiver_checks_each_source_digest_and_scope(self):
        for claim, field in ((self.old, "digest"), (self.delta, "scope")):
            with self.subTest(field=field):
                receipt = deepcopy(self.staged)
                source = next(node for node in receipt["nodes"] if node["claim"] == claim)
                if field == "digest":
                    source["event_sha256"] = "0" * 64
                else:
                    source["claim"]["scope"] = self.old["scope"]
                with self.assertRaises(ValueError):
                    common.verify(**self.grown, witness=self.witness, certificate=receipt)

    def test_archive_needs_the_exact_case_id_and_ordered_options(self):
        for row in ([12, [7, 9]], [11, [9, 7]]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                compose({"scope": self.regraded["scope"], "cases": [row]},
                        self.witness, [self.archive])

    def test_receiver_checks_source_projection_and_witness(self):
        receipt = deepcopy(self.staged)
        projections = receipt["nodes"][-1]["from"]
        projections[0] = projections[1]
        with self.assertRaises(ValueError):
            common.verify(**self.grown, witness=self.witness, certificate=receipt)
        # Both rows offer 9 as well. It needs its own checked proof.
        with self.assertRaises(ValueError):
            common.verify(**self.grown, witness=9, certificate=self.staged)

    def test_two_sources_sharing_a_derivation_replay_it_once(self):
        source = {"claim": self.grown, "proof": self.staged}
        proof = compose(self.grown, self.witness, [source, deepcopy(source)],
                        source_for_case=[0, 1])
        prior = len(self.staged["nodes"])
        self.assertEqual(len(proof["nodes"]), prior + 1)
        self.assertEqual(proof["nodes"][-1]["from"], [[prior - 1, 0], [prior - 1, 1]])
        self.assertEqual(proof["event_sha256"], self.staged["event_sha256"])

    def test_compacting_a_path_authenticates_the_removed_intermediate(self):
        target = {"scope": [4], "cases": self.grown["cases"]}
        source = {"claim": self.grown, "proof": self.staged}
        damaged = deepcopy(source)
        regrade = next(n for n in damaged["proof"]["nodes"] if n["claim"] == self.regraded)
        regrade["event_sha256"] = "0" * 64
        with patch("candle.transport.HISTORY_NODES", 1):
            with self.assertRaises(ValueError):
                compose(target, self.witness, [damaged])
            compact = compose(target, self.witness, [source])

        leaves = [n for n in self.staged["nodes"] if "picks" in n]
        self.assertEqual(len(leaves), 2)
        self.assertCountEqual(compact["nodes"][:-1], leaves)
        self.assertEqual(compact["nodes"][-1]["claim"], target)
        direct = compose(target, self.witness, [self.archive, self.addition])
        self.assertEqual(common.verify(**target, witness=self.witness, certificate=compact),
                         direct["event_sha256"])


if __name__ == "__main__":
    unittest.main()
