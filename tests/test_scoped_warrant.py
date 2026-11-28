"""Lexical elimination of paid native family slots under repeated carrier values."""
import unittest
from unittest.mock import Mock

from examples.scoped_operation import call, declaration, install
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.scoped_operations import Completion, OperationFabric
from runtime.vat import Refused


FAMILY = ["Family", "Nat", 1, [
    [4, True, 9, "arg", {"add": ["arg", "result"]}],
    [6, {"eq": ["arg", 3]}, 91, 72, 138],
]]


def read(binder, site, field):
    return {"warrant": [binder, site, field]}


def program(body, result, reply=FAMILY):
    return OperationProgram.compile({}, {"ask": ("Nat", reply)}, result,
                                    call("ask", 3, "first", call("ask", 5, "second", body)))


class BoundEvidence(unittest.TestCase):
    def setUp(self):
        self.kernel = Mock(wraps=NativeKernel())
        self.fabric = OperationFabric(self.kernel, authorize=lambda *_: True,
                                      family_facts=lambda _: [(9, 3, 13), (9, 5, 15), (91, 72, 138)])
        self.client, provider = self.fabric.vat(1), self.fabric.vat(2)
        operation = provider.evaluate(declaration("Nat", FAMILY))
        constant = OperationProgram.compile({"x": "Nat"}, {}, "Nat", {"return": 10})
        self.service = self.fabric.transfer(provider, self.client, install(provider, operation, "x", constant, values={}))

    def finish(self, source):
        session = self.client.start(source, operations={"ask": self.service})
        for i in range(5):
            step = session.step()
        self.assertIsInstance(step, Completion)
        return step

    def test_lexical_read_does_not_forge_an_origin_row(self):
        result = ("Pair", ("Pair", "Nat", "Nat"), ("Pair", "Bool", "Nat"))
        valid = {"pair": [
            {"pair": [read("first", 4, "witness"), read("second", 4, "witness")]},
            {"pair": [read("first", 6, "present"), {"receipt": ["second", "return", "answer"]}]},
        ]}
        # Both replies are 10. The amount of evidence depends on which call ran.
        guarded = {"if": [read("second", 6, "present"),
                          {"return": {"pair": [{"pair": [read("second", 6, "root"), 0]}, {"pair": [False, 0]}]}},
                          {"return": valid}]}
        got = self.finish(program(guarded, result))
        self.assertEqual(got.value, ((13, 15), (True, 10)))
        self.assertEqual(got.rows, tuple(item.row for item in got.calls))
        for tape in ([0, 13], [0, 15]):
            # The VM gets two lexical scalar cells and one selected actual
            # receipt. Each selected proof value appears as a literal operand.
            self.kernel.evaluate.assert_any_call([(0, 0, 0, 0, 0, 0, 0, 10)] * 2 + [got.rows[-1]], tape)

    def test_missing_slot_refuses_a_witness_even_with_a_sibling_proof(self):
        with self.assertRaisesRegex(Refused, "active case"):
            self.finish(program({"return": read("second", 6, "witness")}, "Nat"))

    def test_warrant_requires_declared_family_case_and_field_type(self):
        for expression, result, reply in [(read("first", 99, "present"), "Bool", FAMILY),
                                          (read("first", 4, "present"), "Nat", FAMILY),
                                          (read("first", 4, "question"), "Nat", "Nat"),
                                          (read("missing", 4, "witness"), "Nat", FAMILY)]:
            with self.subTest(expression=expression), self.assertRaises(Refused):
                program({"return": expression}, result, reply)


if __name__ == "__main__":
    unittest.main()
