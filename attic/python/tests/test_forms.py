"""Generalize chosen occurrences and run the resulting source in a fresh world."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from examples.resident_query import Custodian, field
from runtime.forms import quote_form, read_form
from runtime.language import instantiate


def edit(pc, operand, name, *path):
    return {"pc": pc, "operand": operand, "path": list(path), "name": name}


def ask(world, root, method, arg):
    return {"ask": {"world": world, "root": root, "method": method, "arg": arg}}


class OccurrenceTests(unittest.TestCase):
    def test_select_syntax_occurrences_and_refill_to_recover_source(self):
        program = [ask(2, 8, 5, {"if": [1, {"add": [4, 4]}, 4]}), ask(2, 8, 5, 4)]
        original = copy.deepcopy(program)
        edits = [edit(0, "arg", "x", 1, 0), edit(1, "arg", "x")]
        form = quote_form(program, edits)
        self.assertEqual(instantiate(read_form(form), {"x": 4}), original)
        new = instantiate(read_form(form), {"x": 6})
        self.assertEqual(new[0]["ask"]["arg"], {"if": [1, {"add": [6, 4]}, 4]})
        self.assertEqual(new[1]["ask"]["arg"], 6)
        new[0]["ask"]["arg"] = 77
        self.assertEqual(program, original)
        self.assertEqual(instantiate(read_form(form), {"x": 4}), original)

    def test_overlapping_paths_capture_and_edits_outside_operands_fail(self):
        program = [ask(2, 8, 5, {"add": [1, {"param": "other"}]}),
                   {"put": {"key": field(0, "root"), "version": 0, "value": 9, "cite": [0]}}]
        for edits in (
            [edit(0, "arg", "other", 0)], [edit(1, "key", "x", 0)],
            [edit(1, "cite", "x", 0)], [edit(2, "arg", "x")],
            [edit(0, "arg", "x", 0, 0)], [edit(True, "arg", "x")],
            [edit(0, "arg", "x", -1)], [edit(0, "arg", "x", 2)],
            [edit(0, "arg", "x"), edit(0, "arg", "y", 1)],
            [edit(0, "arg", "x", 1), edit(0, "arg", "y")],
            [edit(0, "arg", "x", 1), edit(0, "arg", "x", 1)],
        ):
            with self.subTest(edits=edits), self.assertRaises(ValueError):
                quote_form(program, edits)

    def test_import_rejects_attached_state_and_malformed_source(self):
        form = quote_form([ask(2, 8, 5, 13)], [])
        for invalid in (dict(form, rows=[]), dict(form, version=True),
                        dict(form, program=[ask(2, 8, 5, field(0, "answer"))])):
            with self.subTest(form=invalid), self.assertRaises(ValueError):
                read_form(invalid)

    def test_erasing_a_selected_observation_erases_its_serialized_bytes(self):
        location = [edit(0, "arg", "criterion")]
        sources = [ask(2, 8, 5, {"eq": [52111, 41]}), ask(2, 8, 5, {"add": [8, 9]})]
        exports = [json.dumps(quote_form([source], location), sort_keys=True) for source in sources]
        self.assertEqual(exports[0], exports[1])
        self.assertNotIn("52111", exports[0])

    def test_quote_emit_edits_outer_bindings_in_their_own_scope(self):
        inner = [ask(2, {"param": "site"}, 5, {"param": "local"})]
        source = [ask(2, 8, 5, 1), {"emit": {
            "program": inner,
            "bind": {"site": {"add": [field(0, "root"), 11]}},
            "cite": [0],
        }}]
        self.assertEqual(read_form(quote_form(source, [])), source)
        lifted = read_form(quote_form(source, [edit(1, "site", "local", 1)]))
        self.assertEqual(lifted[1]["emit"]["bind"]["site"],
                         {"add": [field(0, "root"), {"param": "local"}]})
        self.assertEqual(instantiate(lifted, {"local": 11}), source)
        self.assertEqual(lifted[1]["emit"]["program"], inner)
        for name in ("program", "cite", "local"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                quote_form(source, [edit(1, name, "z")])
        with self.assertRaises(ValueError):
            quote_form(lifted, [edit(0, "arg", "local")])


class RegraftTests(unittest.TestCase):
    def test_a_third_world_changes_the_instrument_after_the_senders_exit(self):
        # Concrete source first ran to completion and made a real edit in Town.
        donor, lab, third = 10, 20, 30
        program = [ask(lab, 4, 7, 1), ask(lab, 4, 8, field(0, "answer")),
                   {"put": {"key": 71, "version": 0, "value": field(1, "answer"), "cite": [0, 1]}}]
        edits = [edit(pc, "world", "provider") for pc in (0, 1)]
        edits += [edit(pc, "root", "cut") for pc in (0, 1)] + [edit(1, "arg", "select")]

        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            with Custodian(path / "donor.db", donor) as town, Custodian(path / "lab.db", lab) as old:
                old.call("publish", root=4, entries=[[7, 1, 193477], [8, 193477, 414622]])
                town.call("start", branch=1, program=program)
                for _ in range(2):
                    question = town.call("tick", branch=1)["question"]
                    town.call("deliver", branch=1, statement=old.call("answer", question=question))
                town.call("tick", branch=1)
                self.assertEqual(town.call("inspect", branch=1)["objects"][0]["value"], 414622)
                package = json.dumps(town.call("quote", branch=1, edits=edits))
                self.assertEqual(json.loads(package), quote_form(program, edits))
                for private_answer in ("193477", "414622"):
                    self.assertNotIn(private_answer, package)

            with Custodian(path / "third.db", third) as receiver:
                receiver.call("publish", root=55, entries=[[7, 1, 15], [8, 18, 43]])
                receiver.call("plant", branch=1, form=json.loads(package))
                virgin = receiver.call("inspect", branch=1)
                self.assertEqual((virgin["pc"], virgin["rows"], virgin["objects"]), (0, [], []))
                receiver.call("fill", branch=1, bindings={
                    "provider": third, "cut": 55,
                    "select": {"add": [field(0, "answer"), {"param": "calibration"}]}})
                q1 = receiver.call("tick", branch=1)["question"]
                self.assertEqual((q1[0], q1[3:]), (third, [third, 55, 7, 1]))
                receiver.call("deliver", branch=1, statement=receiver.call("answer", question=q1))
                pending = receiver.call("tick", branch=1)
                self.assertEqual(pending, {"op": "need", "params": ["calibration"]})
                receiver.call("fill", branch=1, bindings={"calibration": 3})
                q2 = receiver.call("tick", branch=1)["question"]
                self.assertEqual(q2[3:], [third, 55, 8, 18])
                receiver.call("deliver", branch=1, statement=receiver.call("answer", question=q2))
                receiver.call("tick", branch=1)
                saved = receiver.call("inspect", branch=1)
                self.assertEqual(saved["objects"][0]["value"], 43)
                self.assertEqual(saved["objects"][0]["citations"], saved["rows"])
                self.assertEqual(saved["rows"], [[*q1, 15], [*q2, 43]])


if __name__ == "__main__":
    unittest.main()
