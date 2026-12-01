"""An equal encoded answer cannot substitute for a family's own history or edition."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.replay import native_worker
from examples import scoped_family as survey
from examples.scoped_operation import call, declaration, install, var
from runtime import scoped_checkpoint
from runtime.language import NativeKernel
from runtime.operation_program import FamilyAnswer, OperationAnswer, OperationProgram
from runtime.scoped_family import assess, reopen
from runtime.scoped_operations import OperationFabric
from runtime.vat import Refused


class ScopedFamilyReceipt(unittest.TestCase):
    def test_archive_rechecks_the_return_carrier_before_grounding(self):
        kernel = NativeKernel(native_worker())
        for carrier, bad in [("Bool", 2), (["Pair", "Nat", "Bool"], 5)]:
            with self.subTest(carrier=carrier):
                family = ["Family", carrier, 0, []]
                # In Cantor coordinates 5 is the pair (0, 2).
                row = [0] * 7 + [bad]
                with self.assertRaises(Refused):
                    survey.scoped_family.assess(kernel, family, row, [], [])
                words = survey.scoped_family.family_words(family)
                forged = [1, len(words), *words, *row, 0, 0]
                with self.assertRaises(Refused):
                    reopen(kernel, forged, family, row, [], [])

    def test_equal_outer_answer_keeps_the_proof_of_its_own_nested_call(self):
        kernel = NativeKernel(native_worker())
        facts = [survey.WEST_FACT, survey.EAST_FACT, survey.EXTRA_FACT]
        policy = dict(survey.OPEN, grounds=facts)

        def answered(offset):
            image, _ = scoped_checkpoint.start(kernel, survey.source(offset), policy)
            for status in ("asked", "asked", "answered", "answered"):
                image, reached = scoped_checkpoint.advance(kernel, image, policy, policy)
                self.assertEqual(reached["status"], status)
            scoped_checkpoint.verify(kernel, image, policy)
            return image, reached["event"]

        _, west = answered(0)
        east_image, east = answered(2)
        self.assertEqual(west["row"], east["row"])
        self.assertEqual(east["row"][-1], survey.CLEARANCE)
        for receipt, calibration in ((west, 8), (east, 10)):
            proof = receipt["proof"]
            self.assertEqual(proof["journal"][-1][-1], calibration)
            current = reopen(kernel, proof["archive"], survey.FAMILY, receipt["row"], proof["journal"], facts)
            self.assertEqual(current.slots, ((41, 31, calibration, 88),))
            self.assertFalse(current.missing)

        # The cut authorizes both answers. Changing only the archived proof
        # leaves the outer row, all nested returns, and every grant untouched.
        forged = deepcopy(east_image)
        forged["turns"][-1]["event"]["proof"] = west["proof"]
        with self.assertRaises(Refused):
            scoped_checkpoint.verify(kernel, forged, policy)
        with self.assertRaises(Refused):
            reopen(kernel, west["proof"]["archive"], survey.FAMILY, east["row"], east["proof"]["journal"], facts)

        # Even paying the new edition's extra ground cannot turn old proof
        # words into a judgment for that edition.
        grown = assess(kernel, survey.GROWN, west["row"], west["proof"]["journal"], facts)
        self.assertEqual(grown.slots, ((41, 31, 8, 88), (52, 32, 8, 89)))
        self.assertIsNotNone(grown.proof)
        with self.assertRaises(Refused):
            reopen(kernel, west["proof"]["archive"], survey.GROWN, west["row"], west["proof"]["journal"], facts)

    def test_suspended_cursor_checks_its_already_consumed_journal(self):
        kernel = NativeKernel(native_worker())
        facts = [survey.WEST_FACT, survey.EAST_FACT]
        client = OperationProgram.compile(
            {"tile": "Nat"}, {"calibrate": ("Nat", "Nat"), "survey": ("Nat", survey.FAMILY)}, "Nat",
            call("calibrate", var("tile"), "prior", call("survey", survey.PAD, "clearance",
                 {"return": {"warrant": ["clearance", 41, "question"]}})))

        def visit(tile):
            fabric = OperationFabric(kernel, authorize=lambda *args: True, family_facts=lambda invocation: facts)
            provider, caller = fabric.vat(22), fabric.vat(44)

            def publish(result, term):
                op = provider.evaluate(declaration("Nat", result))
                body = OperationProgram.compile({"tile": "Nat"}, {}, "Nat", {"return": term})
                handle = install(provider, op, "tile", body, values={})
                return fabric.transfer(provider, caller, handle)

            links = {"calibrate": publish("Nat", {"add": [var("tile"), 1]}),
                     "survey": publish(survey.FAMILY, survey.CLEARANCE)}
            return caller.execute(client, values={"tile": tile}, operations=links)

        west, east = visit(7), visit(9)
        west_receipt = west.calls[1]
        east_reading, east_receipt = east.calls
        self.assertEqual(west_receipt.row, east_receipt.row)
        self.assertEqual(west_receipt.proof.enclosed, ())
        self.assertEqual(east_receipt.proof.enclosed, ())
        self.assertNotEqual(west_receipt.proof.journal, east_receipt.proof.journal)

        # Both claims have already passed their issuers. Only the earlier
        # calibration in the immutable receiving cursor distinguishes them.
        cursor = client.cursor(kernel, {"tile": 9}).resume(kernel, OperationAnswer(10, (east_reading.row,)))
        stale = FamilyAnswer(survey.CLEARANCE, (west_receipt.row,), west_receipt.proof)
        with self.assertRaises(Refused):
            cursor.resume(kernel, stale)
        current = FamilyAnswer(survey.CLEARANCE, (east_receipt.row,), east_receipt.proof)
        self.assertEqual(cursor.resume(kernel, current).value, 10)


if __name__ == "__main__":
    unittest.main()
