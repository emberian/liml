"""Pay a scoped family and read its proof through a lexical operation binder."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_operation import call, declaration, install
from runtime import scoped_family_session
from runtime.language import NativeKernel
from runtime.operation_program import FamilyAnswer, OperationCall, OperationProgram
from runtime.scoped_operations import OperationFabric
from runtime.vat import Refused


CASE = 41
FAMILY = ["Family", "Nat", 0, [[CASE, True, 5, "arg", "result"], [52, False, 0, 0, 0]]]
FIELDS = ("label", "alternative", "world", "branch", "epoch")


def read(field, offset=0, case=CASE):
    return {"itinerary": ["paid", case, offset, field]}


def client(result, then):
    return OperationProgram.compile({}, {"issue": ("Nat", FAMILY), "route": ("Nat", "Nat")}, result,
                                    call("issue", 7, "paid", then))


class OperationItinerary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())
        fabric = OperationFabric(cls.kernel, authorize=lambda *_: True,
                                 family_facts=lambda _: ((5, 7, 88),))
        provider = fabric.vat(22)
        declaration_ = provider.evaluate(declaration("Nat", FAMILY))
        handler = OperationProgram.compile({"x": "Nat"}, {}, "Nat", {"return": 88})
        bound = install(provider, declaration_, "x", handler, values={})
        caller = fabric.vat(44)
        issuer = fabric.transfer(provider, caller, bound)
        program = OperationProgram.compile({}, {"issue": ("Nat", FAMILY)}, "Nat",
                                           call("issue", 7, "paid", {"return": {"param": "paid"}}))
        cls.caller, cls.issuer = caller, issuer
        receipt, = caller.execute(program, operations={"issue": issuer}).calls
        cls.raw = FamilyAnswer(88, (receipt.row,), receipt.proof)

    def test_policy_ground_has_no_itinerary_and_inactive_case_has_no_step(self):
        for case in (CASE, 52):
            with self.subTest(case=case):
                probe = client("Bool", {"return": read("present", case=case)})
                self.assertFalse(probe.run(self.kernel, {}, [self.raw]).value)
                strict = client("Nat", {"return": read("label", case=case)})
                with self.assertRaisesRegex(Refused, "recorded payment step"):
                    strict.run(self.kernel, {}, [self.raw])

    def test_route_fields_feed_native_arithmetic_branches_and_next_demand(self):
        # Isolate the compiler from graph reconstruction. Its sole projection
        # input below must be the authentic issued proof of this exact return.
        first = (10, 0, 11, 12, 13)
        second = (41, 1, 21, 22, 23)
        with patch.object(scoped_family_session, "itinerary", return_value=(first, second)) as project:
            for offset, row in enumerate((first, second)):
                # A nested product preserves order when comparing all five fields.
                expression, shape, value = read("label", offset), "Nat", row[0]
                for field, coordinate in zip(FIELDS[1:], row[1:]):
                    expression = {"pair": [expression, read(field, offset)]}
                    shape = ["Pair", shape, "Nat"]
                    value = (value, coordinate)
                program = client(shape, {"return": expression})
                project.reset_mock()
                self.assertEqual(program.run(self.kernel, {}, [self.raw]).value, value)
                project.assert_called_once_with(self.raw.proof, CASE)

            code = client("Nat", {"if": [read("present", 1),
                          call("route", {"add": [read("world", 1), {"warrant": ["paid", CASE, "witness"]}]},
                               "ticket", {"return": {"param": "ticket"}}), {"return": 0}]})
            self.assertEqual(code.run(self.kernel, {}, [self.raw]), OperationCall("route", 109))
            self.assertFalse(client("Bool", {"return": read("present", 2)}).run(self.kernel, {}, [self.raw]).value)
            with self.assertRaises(Refused):
                client("Nat", {"return": read("world", 2)}).run(self.kernel, {}, [self.raw])
            self.assertEqual(code.run(self.kernel, {}, [self.raw, 73]).value, 73)

    def test_same_case_and_value_on_two_binders_keep_their_own_derivations(self):
        def twice(result, tail):
            return OperationProgram.compile({}, {"issue": ("Nat", FAMILY)}, result,
                                            call("issue", 7, "a", call("issue", 7, "b", tail)))

        first, second = self.caller.execute(twice("Nat", {"return": 0}), operations={"issue": self.issuer}).calls
        self.assertEqual(first.proof.claims, second.proof.claims)
        self.assertEqual(first.row[-1], second.row[-1])
        self.assertNotEqual(first.row[2], second.row[2])

        def path(proof, case):
            self.assertEqual(case, CASE)
            if proof is first.proof:
                return ((case, 0, 12, 0, 0),)
            self.assertIs(proof, second.proof)
            return ((case, 1, 13, 0, 0),)

        code = twice(("Pair", "Nat", "Nat"), {"return": {"pair": [
            {"itinerary": ["a", CASE, 0, "world"]}, {"itinerary": ["b", CASE, 0, "world"]}]}})
        proofs = [FamilyAnswer(88, (r.row,), r.proof) for r in (first, second)]
        with patch.object(scoped_family_session, "itinerary", side_effect=path):
            self.assertEqual(code.run(self.kernel, {}, proofs).value, (12, 13))

    def test_selector_cannot_mint_a_family_proof_or_rebind_an_unrelated_reply(self):
        code = client("Bool", {"return": read("present")})
        for answer in (88, FamilyAnswer(88, self.raw.rows, {"itinerary": [(1, 2, 3, 4, 5)]}),
                       FamilyAnswer(88, self.raw.rows, replace(self.raw.proof)),
                       FamilyAnswer(87, self.raw.rows, self.raw.proof),
                       FamilyAnswer(88, ((0,) * 8, *self.raw.rows), self.raw.proof)):
            with self.subTest(answer=type(answer)), self.assertRaises(Refused):
                code.run(self.kernel, {}, [answer])

    def test_selectors_are_scoped_at_compile_time(self):
        for expr in (read("present", -1), read("present", True), read("present", case=True),
                     read("present", case=99), read("arbitrary"), {"itinerary": ["x", CASE, 0, "label"]}):
            with self.subTest(expression=expr), self.assertRaises(Refused):
                client("Nat", {"return": expr})
        with self.assertRaisesRegex(Refused, "dependent operation reply binder"):
            OperationProgram.compile({}, {"ordinary": ("Nat", "Nat")}, "Nat",
                                     call("ordinary", 1, "paid", {"return": read("epoch")}))
        with self.assertRaisesRegex(Refused, "dependent operation reply binder"):
            OperationProgram.compile({"paid": "Nat"}, {}, "Bool", {"return": read("present")})
