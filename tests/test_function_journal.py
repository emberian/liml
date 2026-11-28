"""Cross-vat lexical frames remain authenticated when an application becomes a movable script."""
from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from calculus.check import load
from calculus.conversion_functions import form_package, package_words
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


class FunctionJournalTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.paths = {world: Path(tmp.name) / f"{world}.db" for world in (1, 2, 3)}
        self.members = {world: local_member(world, path) for world, path in self.paths.items()}
        self.source = load(ROOT / "calculus/examples/historical-conversion.json")
        with Mesh(self.members) as mesh:
            for world in (1, 2):
                mesh.invoke(world, dict(op="start-script", branch=10, request=self.source["request"], program="id"))
            mesh.invoke(1, {"op": "start-function", "branch": 11,
                            "expression": {"lam": ["Addr", {"do": [{"var": 0}, {"capture": 1}]}]}})
            mesh.invoke(1, {"op": "start-function", "branch": 12, "expression": {"addr": {"cap": 0}},
                            "captures": [{"branch": 10, "root": 100, "phase": "now"}]})
            mesh.carry_function(1, 11, 101, 2, 21)
            mesh.carry_function(1, 12, 102, 2, 22)

    def test_linked_script_carries_and_returns_home_with_its_lexical_path(self):
        apply = dict(op="apply-function", branch=21, argument=22, child=23)
        link = dict(op="instantiate-function", branch=23, child=24, live={"branch": 10, "root": 200})
        with Mesh(self.members) as mesh:
            self.assertEqual(mesh.invoke(2, apply)["type"], "Script")
            self.assertTrue(mesh.invoke(2, apply)["duplicate"])
            self.assertEqual(mesh.invoke(2, link)["revision"], 0)
            self.assertTrue(mesh.invoke(2, link)["duplicate"])
            mesh.carry_script(2, 24, 201, 3, 31)
            outcome = mesh.invoke(3, dict(op="run-script", branch=31, revision=0, budget=1))
            self.assertEqual(outcome["status"], "done")
            event, = outcome["trace"]
            self.assertEqual((event["action"], event["phase"], event["source_phase"]),
                             ("capture", {"past": 0}, {"cap": 0}))
            mesh.carry_script(3, 31, 300, 1, 15)
        with Mesh(self.members) as mesh:
            delivered = mesh.invoke(1, dict(op="output", branch=15))
            self.assertEqual((delivered["checkpoint"], delivered["trace"]), (outcome["checkpoint"], outcome["trace"]))
            self.assertTrue(mesh.carry_script(3, 31, 300, 1, 15)["duplicate"])

    def test_import_rejects_a_different_value_and_replays_each_cited_script(self):
        with Mesh(self.members) as mesh:
            archive = mesh.invoke(1, dict(op="root-info", root=102))["archive"]
            with self.assertRaisesRegex(ValueError, "private"):
                mesh.invoke(3, dict(op="install-function", branch=30, archive=archive))
        with closing(Store(self.paths[3], 3, NativeKernel())) as store:
            modified = deepcopy(archive)
            modified["closure"]["words"] = package_words(form_package({"addr": "now"}, []))
            with self.assertRaisesRegex(ValueError, "lexical closure"):
                store.turn(dict(op="install-function", branch=30, archive=modified))
            modified = deepcopy(archive)
            modified["closure"]["sources"][0]["checkpoint"]["pc"] = 17
            with self.assertRaisesRegex(ValueError, "native replay"):
                store.turn(dict(op="install-function", branch=30, archive=modified))
            self.assertEqual(store.turn(dict(op="install-function", branch=30, archive=archive))["status"], "installed")

    def test_nested_invocation_hides_its_callers_private_pool(self):
        with Mesh(self.members) as mesh:
            mesh.invoke(2, dict(op="apply-function", branch=21, argument=22, child=23))
            mesh.invoke(2, dict(op="instantiate-function", branch=23, child=24, live={"branch": 10, "root": 200}))
            # Branch 24 physically contains the caller's open frame followed by the lexical argument frame.
            physical = mesh.invoke(2, dict(op="inspect", branch=24))["checkpoint"]["history"]
            self.assertEqual(len(physical), 2)
            mesh.invoke(2, {"op": "start-function", "branch": 25,
                            "expression": {"do": [{"addr": {"past": 0}}, {"capture": 1}]}})
            mesh.invoke(2, dict(op="instantiate-function", branch=25, child=26, live={"branch": 24, "root": 201}))
            mesh.carry_script(2, 26, 202, 3, 32)
            unavailable = mesh.invoke(3, dict(op="run-script", branch=32, revision=0, budget=1))
            self.assertEqual((unavailable["status"], unavailable["blocked_source_phase"], unavailable["trace"]),
                             ("missing-cut", {"past": 0}, []))
            with self.assertRaisesRegex(ValueError, "absent"):
                mesh.invoke(2, {"op": "start-function", "branch": 27, "expression": {"addr": {"cap": 0}},
                                "captures": [{"branch": 24, "root": 201, "phase": {"past": 0}}]})

    def test_failed_formation_and_application_roll_back_children_and_pins(self):
        with Mesh(self.members) as mesh:
            with self.assertRaisesRegex(ValueError, "absent"):
                mesh.invoke(2, {"op": "start-function", "branch": 25, "expression": {"addr": {"cap": 0}},
                                "captures": [{"branch": 10, "root": 210, "phase": {"past": 0}}]})
            self.assertIsNone(mesh.invoke(2, {"op": "root-info", "root": 210}))
            with self.assertRaises(ValueError):
                mesh.invoke(2, {"op": "apply-function", "branch": 22, "argument": 21, "child": 25})
            with self.assertRaisesRegex(ValueError, "unknown branch"):
                mesh.invoke(2, {"op": "inspect", "branch": 25})


if __name__ == "__main__":
    unittest.main()
