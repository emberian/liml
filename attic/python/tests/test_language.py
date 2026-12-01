"""Authored open programs, scope at regraft, and native statement inspection."""

import copy
from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.language import NativeKernel, instantiate, plan, reads_at


def field(index, name):
    return {"field": [index, name]}


def ask(world=7, root=4, method=8, arg=3):
    return {"ask": {"world": world, "root": root, "method": method, "arg": arg}}


def put(value, cite, key=2, version=6):
    return {"put": {"key": key, "version": version, "value": value, "cite": cite}}


def emit(program, bindings, cite):
    return {"emit": {"program": program, "bind": bindings, "cite": cite}}


class OpenSyntaxTests(unittest.TestCase):
    def test_substitution_is_simultaneous_and_leaves_the_source_reusable(self):
        program = [ask(root={"param": "site"}, arg={"param": "reading"})]
        before = copy.deepcopy(program)
        derived = instantiate(program, {"site": 11, "reading": {"param": "site"}})
        self.assertEqual(derived, [ask(root=11, arg={"param": "site"})])
        self.assertEqual(instantiate(derived, {"site": 19}), [ask(root=11, arg=19)])
        self.assertEqual(program, before)

    def test_replacement_must_be_in_scope_at_every_use(self):
        program = [ask(arg={"param": "n"}), ask(arg={"param": "n"})]
        with self.assertRaises(ValueError):
            instantiate(program, {"n": field(0, "answer")})
        self.assertEqual(instantiate([ask(), program[1]], {"n": field(0, "answer")}),
                         [ask(), ask(arg=field(0, "answer"))])

    def test_citations_cover_effect_arguments_after_substitution(self):
        # A hole may become a read. Its actual row dependency must be cited
        # even if it determines only the target key or expected version.
        for name in ("key", "version", "value"):
            with self.subTest(name=name):
                effect = put(15, [])
                effect["put"][name] = {"param": "p"}
                with self.assertRaises(ValueError):
                    instantiate([ask(), effect], {"p": field(0, "root")})
                effect["put"]["cite"] = [0]
                result = instantiate([ask(), effect], {"p": field(0, "root")})
                self.assertEqual(result[1]["put"][name], field(0, "root"))

    def test_bad_nodes_and_forward_references_are_rejected_on_install(self):
        for program in ([ask(arg=field(0, "answer"))], [ask(), put(2, [1])],
                        [ask(), put(0, []), ask(arg=field(1, "answer"))],
                        [ask(), ask(arg=field(0, "unknown"))], [ask(arg=True)],
                        [ask(arg={"if": [1, 2]})], [ask(arg={"add": [1, -1]})],
                        [{"ask": {"world": 1, "root": 0, "method": 2}}]):
            with self.subTest(program=program), self.assertRaises(ValueError):
                instantiate(program, {})

    def test_question_dependencies_follow_the_authored_operands_after_filling(self):
        request = ask(world=field(2, "world"),
                      root={"if": [field(2, "answer"), field(0, "root"), field(2, "root")]},
                      arg={"param": "target"})
        program = [ask(), ask(), ask(), request]
        before = copy.deepcopy(program)
        self.assertEqual(reads_at(program, 3), [0, 2])
        filled = instantiate(program, {"target": {"add": [field(1, "arg"), field(0, "arg")]}})
        self.assertEqual(reads_at(filled, 3), [0, 1, 2])
        self.assertEqual(program, before)

    def test_emit_checks_both_scopes_and_requires_citations_for_captures(self):
        child = [ask(arg={"param": "captured"})]
        grandchild_only = [emit(child, {}, [])]
        cases = {
            "work after terminal emit": [emit(child, {}, []), ask()],
            "read outer row inside child": [ask(), emit([ask(arg=field(0, "answer"))], {}, [])],
            "read future row during capture": [emit(child, {"captured": field(0, "answer")}, [])],
            "missing capture citation": [ask(), emit(child, {"captured": field(0, "root")}, [])],
            "capture absent from template": [emit(child, {"unknown": 20}, [])],
            "reach into grandchild scope": [emit(grandchild_only, {"captured": 20}, [])],
        }
        for label, program in cases.items():
            with self.subTest(label=label), self.assertRaises(ValueError):
                instantiate(program, {})


class NativeResidentTests(unittest.TestCase):
    def setUp(self):
        self.kernel = NativeKernel()

    def test_regrafted_query_can_inspect_grounds_and_create_a_new_obligation(self):
        # A second author specializes the followup method. The replacement
        # reads the earlier answer and introduces a new open parameter.
        program = [ask(),
                   ask(world=field(0, "world"), root=field(0, "root"),
                       method={"param": "choose"}, arg=field(0, "answer")),
                   put({"add": [field(0, "world"), field(1, "answer")]}, [0, 1])]
        choose = {"if": [{"eq": [field(0, "answer"), 9]},
                         {"add": [field(0, "method"), {"param": "offset"}]}, 98]}
        gift = instantiate(program, {"choose": choose})
        first = [61, 0, 1, 7, 4, 8, 3, 9]
        self.assertEqual(plan(gift, [], 0, {}, self.kernel), {"op": "ask", **ask()["ask"]})
        self.assertEqual(plan(gift, [first], 1, {}, self.kernel),
                         {"op": "need", "params": ["offset"]})

        # Each recipient reuses the same unfilled gift. Different evidence or
        # a different filling changes which subsequent request is sent.
        for offset, answer, expected_method in ((4, 9, 12), (8, 9, 16), (4, 10, 98)):
            with self.subTest(offset=offset, answer=answer):
                local = instantiate(gift, {"offset": offset})
                row = first[:-1] + [answer]
                request = plan(local, [row], 1, {}, self.kernel)
                self.assertEqual(request, {"op": "ask", "world": 7, "root": 4,
                                           "method": expected_method, "arg": answer})
                second = [61, 0, 2, 7, 4, expected_method, answer, 41]
                self.assertEqual(plan(local, [row, second], 2, {}, self.kernel),
                                 {"op": "put", "key": 2, "version": 6, "value": 48,
                                  "cite": [0, 1]})
                self.assertEqual(plan(local, [row, second], 3, {}, self.kernel), {"op": "done"})

    def test_authored_arithmetic_uses_naturals_beyond_a_machine_word(self):
        n = 2 ** 80
        program = [ask(arg={"add": [{"param": "offset"}, n]})]
        self.assertEqual(plan(program, [], 0, {"offset": 29}, self.kernel)["arg"], n + 29)

    def test_emit_captures_named_values_and_the_recipient_owns_the_remaining_holes(self):
        child = [ask(root={"param": "site"}, arg={"param": "reading"}),
                 put(field(0, "answer"), [0])]
        program = [ask(root={"param": "site"}),
                   emit(child, {"reading": {"add": [field(0, "answer"), 1]}}, [0])]
        original = copy.deepcopy(program)
        parent_row = [31, 2, 1, 7, 3, 8, 3, 15]
        exported = plan(program, [parent_row], 1, {"site": 3}, self.kernel)
        expected = [ask(root={"param": "site"}, arg=16), put(field(0, "answer"), [0])]
        self.assertEqual(exported, {"op": "emit", "form": {"version": 1, "program": expected},
                                    "cite": [0]})
        self.assertEqual(reads_at(program, 1), [0])
        self.assertEqual(program, original)

        gift = exported["form"]["program"]
        self.assertEqual(plan(gift, [], 0, {}, self.kernel), {"op": "need", "params": ["site"]})
        for root, own_answer in ((41, 9), (87, 28)):
            with self.subTest(root=root):
                recipient = instantiate(gift, {"site": root})
                self.assertEqual(plan(recipient, [], 0, {}, self.kernel),
                                 {"op": "ask", **ask(root=root, arg=16)["ask"]})
                own_row = [91, 4, 1, 7, root, 8, 16, own_answer]
                self.assertEqual(plan(recipient, [own_row], 1, {}, self.kernel),
                                 {"op": "put", "key": 2, "version": 6, "value": own_answer,
                                  "cite": [0]})

    def test_finite_nested_emit_crosses_each_explicit_capture_boundary(self):
        grandchild = [ask(arg={"param": "n"}, method={"param": "sensor"})]
        middle = [emit(grandchild, {"n": {"param": "relay"}}, [])]
        program = [ask(), emit(middle, {"relay": field(0, "answer")}, [0])]
        row = [73, 1, 0, 7, 4, 8, 3, 101]
        first_gift = plan(program, [row], 1, {}, self.kernel)["form"]["program"]
        second_gift = plan(first_gift, [], 0, {}, self.kernel)
        self.assertEqual(second_gift, {"op": "emit", "cite": [], "form": {"version": 1,
                         "program": [ask(arg=101, method={"param": "sensor"})]}})

    def test_authored_field_names_address_the_declared_wire_positions(self):
        # Distinct sentinels also catch a roots/worlds or branch/slot permutation
        # shared by both sides of an otherwise successful integration example.
        names = ("caller", "branch", "slot", "world", "root", "method", "arg", "answer")
        row = list(range(10, 18))
        for start in (0, 4):
            followup = ask(*(field(0, name) for name in names[start:start + 4]))
            program = [ask(world=13, root=14, method=15, arg=16), followup]
            self.assertEqual(plan(program, [row], 1, {}, self.kernel),
                             {"op": "ask", **ask(*row[start:start + 4])["ask"]})

    def test_admission_checks_every_question_field_with_the_answer_fixed(self):
        question = [5, 3, 1, 7, 4, 8, 2]
        self.assertTrue(self.kernel.admits(question, question + [1]))
        for i in range(len(question)):
            with self.subTest(field=i):
                other = list(question)
                other[i] += 1
                self.assertTrue(self.kernel.admits(other, other + [1]))
                self.assertFalse(self.kernel.admits(question, other + [1]))


if __name__ == "__main__":
    unittest.main()
