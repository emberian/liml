"""A portable least-donation certificate belongs to the receiving evidence cut."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from calculus.check import check, load, packet
from examples.future_certificates import run
from runtime.language import NativeKernel
from runtime.resident import Store


class FutureCertificates(unittest.TestCase):
    def test_affine_guard_addresses_share_the_portable_branch_encoding(self):
        examples = Path(__file__).resolve().parents[1] / "calculus" / "examples"
        doc = load(examples / "future-affine.json")
        raw = dict(doc, certificate={"uniform": {"seed": [0], "branches": [3, 7]}})
        mixed = dict(doc, certificate={"uniform": {"seed": [0], "branches": [3], "impossible": [3]}})
        self.assertEqual(packet(doc), packet(raw))
        self.assertEqual(packet(mixed), packet(raw))
        for address in (0, -1, True):
            with self.subTest(address=address), self.assertRaises(ValueError):
                packet(dict(doc, certificate={"uniform": {"seed": [0], "impossible": [address]}}))

    def test_affine_pruning_rechecks_captured_bias_and_branch_evidence(self):
        examples = Path(__file__).resolve().parents[1] / "calculus" / "examples"
        simple = check(load(examples / "future-affine.json"))
        self.assertEqual(simple["descriptor"], {"event": {"result": {"type": "Nat", "value": 7}}, "unpaid": []})

        doc = load(examples / "future-affine-context.json")
        result = check(doc)
        event = {"result": {"type": {"ground": [3, 9]}, "value": 21}}
        self.assertEqual(result["descriptor"], {"event": event, "unpaid": [[3, 9, 21]]})
        reopen = {"op": doc["op"], "archive": result["archive"]}
        paid = check(dict(reopen, facts=[*doc["facts"], [3, 9, 21]]))
        self.assertEqual(paid["descriptor"], {"event": event, "unpaid": []})
        for remaining in ([[11, 4, 5]], [[6, 1, 2]]):
            with self.subTest(remaining=remaining):
                self.assertEqual(check(dict(reopen, facts=remaining))["status"], "refused")
        self.assertEqual(check(dict(doc, locals=[1, 5]))["status"], "refused")

    def test_archive_rechecks_against_the_receiving_vat(self):
        claims = run()
        self.assertEqual(claims["uniform"]["descriptor"],
                         {"event": {"result": {"type": "Nat", "value": 7}}, "unpaid": [[3, 7, 11]]})
        self.assertEqual(claims["uniform_after_donation"]["descriptor"]["unpaid"], [])
        self.assertEqual(claims["separator_after_donation"]["status"], "refused")
        archive = claims["separator"]["archive"]
        with TemporaryDirectory() as directory, closing(Store(Path(directory) / "vat.db", 1, NativeKernel())) as store:
            verify = {"op": "verify-hole-future", "archive": archive}
            self.assertEqual((store.turn(verify)["status"], store.turn(verify)["cut_version"]), ("separator", 0))
            with self.assertRaises(ValueError):
                store.turn(dict(verify, facts=[]))
            store.turn({"op": "growth-cut", "version": 0, "facts": [[3, 7, 11]]})
            current = store.turn(verify)
            self.assertEqual((current["status"], current["cut_version"]), ("refused", 1))
        self.assertEqual(check(dict(verify, archive=archive + [0]))["status"], "malformed")

    def test_seed_cannot_steal_a_branch_selector_in_source_notation(self):
        with self.assertRaises(ValueError):
            packet({"op": "verify-hole-future", "arity": 1, "context": [], "locals": [],
                    "schema": {"return": {"type": "Nat", "term": {"lit": 0}}},
                    "slots": [], "certificate": {"uniform": {"seed": [], "branches": [3]}}})
