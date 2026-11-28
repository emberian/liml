from types import SimpleNamespace
import unittest

from cake.replay import native_worker
from calculus.authored_resident import _pair, _perform, _var
from runtime import section_attenuation, section_attenuation_source, section_view, section_view_native
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.vat import Refused


MEMBERSHIP = [{"name": 501, "from": 40}]
FORWARD = [dict(MEMBERSHIP[0], reading=True, path=[{"index": 1, "from": 7, "expect": 0, "as": 9}])]


def relay_program():
    # When the parent's reading is true, require its explicit callback at
    # index 7 before forwarding a locally renamed callback to the next vat.
    address = _var("alias")
    callback = _perform("step", _pair(address, 7), "hop", {"return": {
        "if": [{"eq": [_var("hop"), _pair(True, 0)]}, 2, 1]}})
    inspect = _perform("reading", address, "code", {"if": [
        {"eq": [_var("code"), 3]}, callback, {"return": 1}]})
    body = _perform("member", address, "known", {"if": [_var("known"), inspect, {"return": 0}]})
    methods = {m: section_view.METHODS[m] for m in ("member", "reading", "step")}
    program = OperationProgram.compile({"alias": "Nat"}, methods, "Nat", body)
    return {"resident": program.source(), "inputs": {"alias": 40}, "alternatives": [[], MEMBERSHIP, FORWARD]}


class SectionAttenuationSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        worker = section_view_native.open_worker()
        cls.addClassCleanup(worker.close)
        cls.store = SimpleNamespace(kernel=NativeKernel(native_worker()), _section_view_worker=worker)

    def resolve(self, rows, held, program):
        return section_attenuation_source.resolve(self.store, {"methods": held, "rows": rows}, program)

    def test_actual_reading_and_callback_control_the_onward_surface(self):
        source = relay_program()
        for code, hops, held, expected, expected_table in (
                (3, [[7, 0]], [1, 2, 4], FORWARD, [[501, 3, None, [[1, 9]]]]),
                (3, [], [1, 2, 4], MEMBERSHIP, [[501, 0, None, []]]),
                (2, [[7, 0]], [1, 2], MEMBERSHIP, [[501, 0, None, []]])):
            with self.subTest(code=code, hops=hops):
                rows = [[40, code, 12345, hops]]
                rules, trace = self.resolve(rows, held, source)
                self.assertEqual(rules, expected)
                reads = [{"method": "member", "argument": 40, "answer": True},
                         {"method": "reading", "argument": 40, "answer": code}]
                if code == 3:
                    reads.append({"method": "step", "argument": [40, 7], "answer": [bool(hops), 0]})
                self.assertEqual(trace, reads)
                output, _ = section_attenuation.run(self.store._section_view_worker, rows, held, rules)
                self.assertEqual(output, expected_table)

    def test_absence_and_lack_of_method_authority_have_different_outcomes(self):
        self.assertEqual(self.resolve([], [1], relay_program()),
                         ([], [{"method": "member", "argument": 40, "answer": False}]))
        with self.assertRaisesRegex(Refused, "unheld.*step"):
            self.resolve([[40, 3, None, [[7, 0]]]], [1, 2], relay_program())
        # Even a resident which proposes unconditional disclosure must pay
        # the native lowering's membership and field permission checks.
        choose = OperationProgram.compile({}, {}, "Nat", {"return": 0}).source()
        source = {"resident": choose, "inputs": {}, "alternatives": [FORWARD]}
        for rows, held in (([], [1, 2, 4]), ([[40, 3, None, [[7, 0]]]], [1])):
            rules, trace = self.resolve(rows, held, source)
            self.assertEqual((rules, trace), (FORWARD, []))
            table, _ = section_attenuation.run(self.store._section_view_worker, rows, held, rules)
            self.assertIsNone(table)

    def test_same_resident_on_changed_view_uses_only_reached_public_answers(self):
        source = relay_program()
        held = [1, 2, 4]
        first = self.resolve([[40, 3, 123, [[7, 0]]]], held, source)
        hidden = self.resolve([[10, 4, 657, []], [40, 3, None, [[9, 5], [7, 0]]]], held, source)
        self.assertEqual(first, hidden)
        refreshed = self.resolve([[40, 3, 123, [[7, 6]]]], held, source)
        self.assertEqual((first[0], refreshed[0]), (FORWARD, MEMBERSHIP))
        self.assertEqual(first[1][:-1], refreshed[1][:-1])
        self.assertEqual((first[1][-1]["answer"], refreshed[1][-1]["answer"]), ([True, 0], [True, 6]))

    def test_type_checks_index_and_lexical_inputs(self):
        for result_type, body, ops, error in (
                ("Bool", {"return": True}, {}, "natural alternative"),
                ("Nat", {"return": 1}, {}, "outside.*menu"),
                ("Nat", {"return": 0}, {"origin": ("Nat", "Nat")}, "incompatible signature"),
                ("Nat", {"return": 0}, {"details": ("Nat", "Nat")}, "unknown view method"),
                ("Nat", {"return": {"evidence": [0, "answer"]}}, {}, "missing evidence")):
            with self.subTest(error=error), self.assertRaisesRegex(Refused, error):
                program = OperationProgram.compile({}, ops, result_type, body).source()
                self.resolve([], [], {"resident": program, "inputs": {}, "alternatives": [[]]})
        source = dict(relay_program(), inputs={"alias": False})
        with self.assertRaisesRegex(Refused, "natural"):
            self.resolve([], [], source)
        self.assertEqual(self.resolve([], [], MEMBERSHIP), (MEMBERSHIP, []))

    def test_well_formed_menu_validates_dormant_code_without_acquiring_it(self):
        choose = OperationProgram.compile({}, {}, "Nat", {"return": 0}).source()
        for bad in ([{"name": False, "from": 1}], [{"from": 1}], [{"name": 3, "from": 1, "reading": 1}],
                    [{"name": 3, "from": 1, "path": [{"index": 0, "from": 7, "as": 9}]}]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.resolve([], [], {"resident": choose, "inputs": {}, "alternatives": [[], bad]})
        # A valid unselected program can ask for a grant which is absent at this cut.
        self.assertEqual(self.resolve([], [], {"resident": choose, "inputs": {}, "alternatives": [[], FORWARD]}),
                         ([], []))

    def test_old_questions_do_not_determine_the_new_continuation_after_a_change(self):
        source = relay_program()
        held = [1, 2, 4]
        historical = [[40, 2, None, []]]
        opened = [[40, 3, None, [[7, 0]]]]
        closed = [[40, 3, None, []]]
        _, old_trace = self.resolve(historical, held, source)
        worker = self.store._section_view_worker

        def old_questions_on(rows):
            table = section_view_native.table(rows)
            return [section_view_native.read(worker, table, row["method"], row["argument"]) for row in old_trace]

        self.assertEqual(old_questions_on(historical), [True, 2])
        self.assertEqual(old_questions_on(opened), old_questions_on(closed))
        self.assertEqual(old_questions_on(opened), [True, 3])
        for rows, rule, hop in ((opened, FORWARD, [True, 0]), (closed, MEMBERSHIP, [False, 0])):
            rules, trace = self.resolve(rows, held, source)
            self.assertEqual(rules, rule)
            self.assertEqual(trace[-1], {"method": "step", "argument": [40, 7], "answer": hop})

    def test_equal_rule_lists_remember_distinct_authored_choices(self):
        resident = OperationProgram.compile({"choice": "Nat"}, {}, "Nat", {"return": _var("choice")}).source()
        binding = {"rows": [], "methods": []}
        for index in (0, 1):
            program = {"resident": resident, "inputs": {"choice": index}, "alternatives": [MEMBERSHIP, MEMBERSHIP]}
            self.assertEqual(section_attenuation_source.select(self.store, binding, program), (MEMBERSHIP, [], index))
        self.assertEqual(section_attenuation_source.select(self.store, binding, MEMBERSHIP), (MEMBERSHIP, [], None))
