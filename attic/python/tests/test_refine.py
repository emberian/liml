"""Recipient-authored protocols can add independent custodians and evidence."""
import copy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.forms import quote_form, read_form
from runtime.mesh import Mesh, local_member
from runtime.refine import refine_read


def ask(world, root, method, arg):
    return {"ask": {"world": world, "root": root, "method": method, "arg": arg}}


def put(key, version, value, cite):
    return {"put": {"key": key, "version": version, "value": value, "cite": cite}}


def field(row, name="answer"):
    return {"field": [row, name]}


class ReadRefinementTests(unittest.TestCase):
    def test_reindexes_the_suffix_and_preserves_prefix_binders(self):
        provider = ask(3, 4, 5, 6)
        prefix = [provider, put(9, 0, field(0), [0])]
        old = prefix + [
            provider, ask(field(0), field(1, "world"), 1, 0),
            put(field(0), field(1, "slot"),
                {"if": [field(1, "root"), field(2), 71]}, [0, 1, 2])]
        form = quote_form(old, [])
        original = copy.deepcopy(form)
        # At PC 2, precisely one earlier ask has bound a statement. Row 1
        # inside our fragment names its first reply, unlike row 1 in the suffix.
        fragment = [ask(field(0), 1, 1, 0),
                    ask(field(1), 2, 2, {"param": "site"}),
                    ask(field(2), 3, 3, field(0))]
        new = read_form(refine_read(form, 2, fragment))
        self.assertEqual(new, prefix + fragment + [
            ask(field(0), field(3, "world"), 1, 0),
            put(field(0), field(3, "slot"),
                {"if": [field(3, "root"), field(4), 71]}, [0, 3, 4])])
        new[2]["ask"]["world"] = 999
        self.assertEqual(fragment[0]["ask"]["world"], field(0))
        self.assertEqual(form, original)

    def test_identity_and_invalid_fragments(self):
        original = ask(1, 2, 3, 4)
        form = quote_form([original, put(0, 0, field(0), [0])], [])
        self.assertEqual(refine_read(form, 0, [original]), form)
        for pc, fragment in [
                (1, [original]), (True, [original]), (0, []),
                (0, [put(0, 0, 0, [])]), (0, [ask(field(0), 0, 1, 2)]),
                (0, [original, ask(field(1), 2, 3, 4)])]:
            with self.subTest(pc=pc, fragment=fragment), self.assertRaises(ValueError):
                refine_read(form, pc, fragment)

    def test_emit_reindexes_outer_captures_but_preserves_the_template_scope(self):
        old_ask = ask(4, 5, 6, 7)
        inner = [ask(4, {"param": "root"}, 6, 0), put(0, 0, field(0), [0])]
        compiled = {"emit": {"program": inner, "bind": {"root": field(0, "root")}, "cite": [0]}}
        gift = quote_form([old_ask, compiled], [])
        derived = read_form(refine_read(gift, 0, [old_ask, ask(field(0), 12, 3, 4)]))
        self.assertEqual(derived[2], {"emit": {"program": inner,
                                               "bind": {"root": field(1, "root")}, "cite": [1]}})

    def test_receiving_world_replaces_one_read_with_discovery_and_measurement(self):
        publisher, receiver, registry, sensor = 10, 11, 20, 21
        with tempfile.TemporaryDirectory() as directory:
            members = {w: local_member(w, Path(directory) / f"{w}.sqlite")
                       for w in (publisher, receiver, registry, sensor)}
            with Mesh(members) as mesh:
                mesh.invoke(registry, {"op": "publish", "root": 91, "entries": [[9, 3, sensor]]})
                mesh.invoke(sensor, {"op": "publish", "root": 22, "entries": [[91, 9, 44]]})
                mesh.invoke(publisher, {"op": "publish", "root": 14, "entries": [[5, 0, 6]]})
                program = [
                    ask(publisher, 14, 5, 0),
                    put(1, 0, {"add": [field(0), field(0, "world")]}, [0]),
                ]
                mesh.invoke(publisher, {"op": "start", "branch": 1, "program": program})
                published = mesh.invoke(publisher, {"op": "quote", "branch": 1, "edits": []})
                mesh.invoke(receiver, {"op": "plant", "branch": 7, "form": published})
                refined = mesh.invoke(receiver, {
                    "op": "refine", "branch": 7, "pc": 0, "fragment": [
                        ask(registry, 91, 9, 3),
                        ask(field(0), 22, 91, field(0, "method"))]})
                mesh.invoke(receiver, {"op": "plant", "branch": 8, "form": refined})
                discover = mesh.advance(receiver, 8)["statement"]
                measured = mesh.advance(receiver, 8)["statement"]
                self.assertEqual(discover, [receiver, 8, 0, registry, 91, 9, 3, sensor])
                self.assertEqual(measured, [receiver, 8, 1, sensor, 22, 91, 9, 44])
                effect = mesh.advance(receiver, 8)
                self.assertEqual(effect["value"], 44 + sensor)
                self.assertEqual(effect["citations"], [measured])
                view = mesh.invoke(receiver, {"op": "inspect", "branch": 8})
                queries = [event for event in view["events"] if event["op"] == "ask"]
                self.assertEqual(queries[1]["citations"], [discover])
                for world, row in ((sensor, measured), (registry, discover)):
                    self.assertEqual(mesh.invoke(world, {"op": "explain", "question": row[:-1]}), row)
                self.assertEqual(mesh.invoke(receiver, {"op": "inspect", "branch": 7})["rows"], [])
                # The original computation still reads and cites its own instrument.
                source = mesh.advance(publisher, 1)["statement"]
                original_effect = mesh.advance(publisher, 1)
                self.assertEqual(original_effect["value"], 6 + publisher)
                self.assertEqual(original_effect["citations"], [source])


if __name__ == "__main__":
    unittest.main()
