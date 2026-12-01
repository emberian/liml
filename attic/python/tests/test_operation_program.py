"""Independent effect clients and handlers on the translated resident expression VM."""
import unittest
from unittest.mock import Mock

from cake.replay import native_worker
from runtime.language import FIELDS, NativeKernel
from runtime.operation_program import (OperationAnswer, OperationCall, OperationCursor, OperationProgram, OperationReturn,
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

    def test_forks_compute_only_the_tail_with_each_accepted_answer_and_its_evidence(self):
        program = OperationProgram.compile({"ready": "Bool"}, {"ask": ("Nat", "Bool"), "next": ("Nat", "Nat")}, "Nat", {
            "if": [{"param": "ready"}, {"perform": {"op": "ask", "arg": {"add": [3, 4]}, "bind": "yes",
                    "then": {"if": [{"param": "yes"},
                                     {"perform": {"op": "next", "arg": {"receipt": ["yes", "return", "world"]},
                                                  "bind": "v", "then": {"return": {"param": "v"}}}},
                                     {"return": 0}]}}}, {"return": 3}]})
        traced = Mock(wraps=self.kernel)
        values = {"ready": True}
        old = program.cursor(traced, values)
        self.assertIsInstance(old, OperationCursor)
        self.assertEqual(old.call, OperationCall("ask", 7))
        self.assertEqual(traced.evaluate.call_count, 2)
        for world in (17, 63):
            reply = OperationAnswer(True, [(1, 2, 3, world, 5, 6, 7, 1)])
            traced.reset_mock()
            branch = old.resume(traced, reply)
            self.assertEqual(branch.call, OperationCall("next", world))
            self.assertEqual(traced.evaluate.call_count, 2)
            traced.reset_mock()
            self.assertEqual(program.cursor(traced, values, [reply]), branch)
            self.assertEqual(traced.evaluate.call_count, 4)
            self.assertEqual(branch.resume(traced, 77), program.run(self.kernel, values, [reply, 77]))
        self.assertEqual(old.resume(traced, False), OperationReturn(0))
        self.assertEqual(old.call, OperationCall("ask", 7))

    def test_live_grants_are_checked_even_when_the_provider_result_is_cached(self):
        from examples.scoped_operation import declaration, install
        from runtime.scoped_operations import OperationFabric

        refused = set()
        native = Mock(wraps=self.kernel)
        fabric = OperationFabric(native, authorize=lambda action, *_: action not in refused)
        client, provider = fabric.vat(1), fabric.vat(2)
        op = provider.evaluate(declaration("Nat", "Nat"))
        handler = OperationProgram.compile({"v": "Nat"}, {}, "Nat", {"return": {"add": [{"param": "v"}, 1]}})
        handle = fabric.transfer(provider, client, install(provider, op, "v", handler, values={}))
        caller = OperationProgram.compile({}, {"get": ("Nat", "Nat")}, "Nat", {
            "perform": {"op": "get", "arg": 10, "bind": "x", "then": {"return": {"param": "x"}}}})
        session = client.start(caller, operations={"get": handle})
        session.step()
        self.assertEqual(native.evaluate.call_count, 1)

        refused.add("return")
        for _ in range(2):
            with self.assertRaisesRegex(Refused, "return"):
                session.step()
            self.assertEqual(native.evaluate.call_count, 2)
        refused.clear()
        refused.add("call")
        with self.assertRaisesRegex(Refused, "call"):
            session.step()
        self.assertEqual(native.evaluate.call_count, 2)
        refused.clear()
        session.step()
        self.assertEqual(native.evaluate.call_count, 2)
        self.assertEqual(native.admits.call_count, 1)
        self.assertEqual(session.step().value, 11)
        self.assertEqual(native.evaluate.call_count, 3)
