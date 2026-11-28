"""Independent effect clients and handlers on the translated resident expression VM."""
import unittest

from cake.replay import native_worker
from runtime.language import FIELDS, NativeKernel
from runtime.operation_program import (OperationAnswer, OperationCall, OperationProgram, OperationReturn,
                                      decode_value, encode_value, freeze_value)
from runtime.vat import Refused


PAIR = ("Pair", "Nat", "Bool")


class OperationPrograms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker("vat-worker"))

    def test_typed_reply_selects_a_different_next_request_and_then_an_observation(self):
        answer = {"param": "response"}
        ticket = {"fst": answer}
        code = {"perform": {"op": "lookup", "arg": {"param": "start"}, "bind": "response", "then":
                {"if": [{"snd": answer},
                        {"perform": {"op": "reserve", "arg": {"add": [ticket, {"evidence": [0, "world"]}]},
                                     "bind": "seat", "then": {"return": {"param": "seat"}}}},
                        {"return": ticket}]}}}
        program = OperationProgram.compile({"start": "Nat"}, {"lookup": ("Nat", PAIR), "reserve": ("Nat", "Nat")},
                                           "Nat", code)
        saved = OperationProgram.from_source(program.source())
        state = {"start": 4}
        self.assertEqual(saved.run(self.kernel, state), OperationCall("lookup", 4))
        row = (11, 12, 13, 6, 15, 16, 4, encode_value(PAIR, (20, True)))
        paid = OperationAnswer((20, True), (row,))
        self.assertEqual(saved.run(self.kernel, state, [paid]), OperationCall("reserve", 26))
        self.assertEqual(saved.run(self.kernel, state, [paid, 90]), OperationReturn(90))
        self.assertEqual(saved.run(self.kernel, state, [(20, False)]), OperationReturn(20))
        with self.assertRaises(Refused):
            saved.run(self.kernel, state, [(20, True)])
        with self.assertRaises(Refused):
            saved.run(self.kernel, state, [(20, False), 90])

    def test_evidence_fields_are_exact_and_never_visible_before_their_own_return(self):
        row = (10, 20, 30, 40, 50, 60, 70, 80)
        for index, field in enumerate(FIELDS):
            program = OperationProgram.compile({}, {}, "Nat", {"return": {"evidence": [0, field]}})
            self.assertEqual(program.run(self.kernel, {}, evidence=[row]), OperationReturn(row[index]))
        premature = OperationProgram.compile({}, {"ask": ("Nat", "Nat")}, "Nat", {
            "perform": {"op": "ask", "arg": {"field": [0, "answer"]}, "bind": "x", "then": {"return": 0}}})
        with self.assertRaises(Refused):
            premature.run(self.kernel, {}, [OperationAnswer(0, (row,))])

    def test_product_codec_large_values_and_duplicate_binder_refusal(self):
        enormous = 10 ** 120 + 37
        shape = ("Pair", PAIR, ("Pair", "Bool", "Nat"))
        value = ((enormous, True), (False, enormous + 1))
        self.assertEqual(decode_value(shape, encode_value(shape, value)), value)
        with self.assertRaises(Refused):
            decode_value("Bool", 2)
        with self.assertRaises(Refused):
            encode_value("Nat", True)
        with self.assertRaises(Refused):
            OperationProgram.compile({"x": "Nat"}, {"ask": ("Nat", "Bool")}, "Nat", {
                "perform": {"op": "ask", "arg": 0, "bind": "x", "then": {"return": 0}}})
        with self.assertRaises(Refused):
            OperationProgram.compile({}, {}, "Nat", {"if": [0, {"return": 1}, {"return": 2}]})

    def test_product_equality_and_pure_choice_compile_to_native_expressions(self):
        program = OperationProgram.compile({"left": PAIR, "right": PAIR}, {}, PAIR, {
            "return": {"if": [{"eq": [{"param": "left"}, {"param": "right"}]},
                              {"param": "left"}, {"pair": [0, False]}]}})
        self.assertEqual(program.run(self.kernel, {"right": (17, True), "left": (17, True)}),
                         OperationReturn((17, True)))
        self.assertEqual(program.run(self.kernel, {"right": (17, True), "left": (17, False)}),
                         OperationReturn((0, False)))

    def test_named_receipt_follows_its_own_operation_through_nested_evidence(self):
        receipt = lambda binder, index: {"receipt": [binder, index, "world"]}
        body = {"perform": {"op": "read", "arg": 0, "bind": "first", "then":
                {"perform": {"op": "read", "arg": 1, "bind": "second", "then":
                 {"return": {"pair": [{"evidence": [0, "world"]},
                            {"pair": [receipt("first", "return"),
                                      {"pair": [receipt("second", 0), receipt("second", "return")]}]}]}}}}}}
        shape = ("Pair", "Nat", ("Pair", "Nat", ("Pair", "Nat", "Nat")))
        program = OperationProgram.compile({}, {"read": ("Nat", "Nat")}, shape, body)
        row = lambda world: (1, 2, 3, world, 5, 6, 7, 8)
        replies = [OperationAnswer(8, [row(20)]), OperationAnswer(8, [row(30), row(40)])]
        for previous in ([row(10)], [row(10), row(11), row(12)]):
            self.assertEqual(program.run(self.kernel, {}, replies, evidence=previous),
                             OperationReturn((10, (20, (30, 40)))))
        with self.assertRaises(Refused):
            program.run(self.kernel, {}, [replies[0], 8], evidence=[row(10)])
        with self.assertRaises(Refused):
            OperationProgram.compile({"first": "Nat"}, {}, "Nat", {"return": receipt("first", "return")})

    def test_product_capture_and_accepted_rows_are_immutable_across_suspension(self):
        shape = ("Pair", "Bool", ("Pair", "Nat", "Nat"))
        mutable = [True, [1, 2]]
        row = [11, 12, 13, 6, 15, 16, 4, 20]
        saved = freeze_value(shape, mutable)
        answer = OperationAnswer(mutable, [row])
        mutable[1][0] = 100
        row[3] = 44
        self.assertEqual(saved, (True, (1, 2)))
        self.assertEqual(answer.value, saved)
        self.assertEqual(answer.rows[0][3], 6)

    def test_projecting_a_strict_product_retains_its_evidence_requirement(self):
        program = OperationProgram.compile({}, {}, "Nat", {
            "return": {"fst": {"pair": [42, {"evidence": [0, "world"]}]}}})
        with self.assertRaises(Refused):
            program.run(self.kernel, {})
        self.assertEqual(program.run(self.kernel, {}, evidence=[(0,) * 8]), OperationReturn(42))
