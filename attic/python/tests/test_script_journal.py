"""Recover script turns after a lost reply and authenticate a multi-vat checkpoint on import."""
from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from calculus.check import load
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


class ScriptJournalTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.paths = {world: Path(self.directory.name) / f"{world}.db" for world in (1, 2, 3)}
        self.members = {world: local_member(world, path) for world, path in self.paths.items()}
        request = load(ROOT / "calculus/examples/grow-request.json")
        self.facts = request.pop("facts")
        self.start = {"op": "start-script", "branch": 10, "program": {"do": ["now", {"capture": 1}]},
                      "request": request}

    def test_initial_pin_and_replay_reject_an_invented_pc(self):
        with Mesh(self.members) as mesh:
            self.assertEqual(mesh.invoke(1, self.start)["revision"], 0)
            self.assertTrue(mesh.invoke(1, self.start)["duplicate"])
            self.assertEqual(mesh.carry_script(1, 10, 55, 2, 20)["status"], "installed")
            self.assertTrue(mesh.carry_script(1, 10, 55, 2, 20)["duplicate"])
            archive = mesh.invoke(1, {"op": "root-info", "root": 55})["archive"]
            with self.assertRaises(ValueError):
                mesh.invoke(2, {"op": "install-script", "branch": 21, "archive": archive})
        with closing(Store(self.paths[3], 3, NativeKernel())) as store:
            modified = deepcopy(archive)
            modified["checkpoint"]["pc"] = 1
            with self.assertRaisesRegex(ValueError, "checkpoint differs"):
                store.turn({"op": "install-script", "branch": 30, "archive": modified})
            result = store.turn({"op": "install-script", "branch": 30, "archive": archive})
            self.assertEqual(result["status"], "installed")
            with self.assertRaisesRegex(ValueError, "source pin"):
                store.turn({"op": "install-script", "branch": 31, "archive": modified})

    def test_retry_reuses_historical_receipt_after_another_cut_and_two_handoffs(self):
        first = {"op": "run-script", "branch": 10, "revision": 0, "budget": 0}
        with Mesh(self.members) as mesh:
            mesh.invoke(1, self.start)
            paused = mesh.invoke(1, first)
            self.assertEqual((paused["status"], paused["revision"], paused["cut_version"]), ("paused", 1, 0))
            mesh.invoke(1, {"op": "growth-cut", "version": 0, "facts": self.facts})
        with Mesh(self.members) as mesh:
            self.assertEqual(mesh.invoke(1, first), dict(paused, duplicate=True))
            with self.assertRaisesRegex(ValueError, "revision"):
                mesh.invoke(1, dict(first, budget=1))
            mesh.carry_script(1, 10, 55, 2, 20)
            mesh.invoke(2, {"op": "growth-cut", "version": 0, "facts": self.facts})
            finished = mesh.advance(2, 20, budget=1)
            self.assertEqual(finished["status"], "done")
            mesh.carry_script(2, 20, 56, 3, 30)
            carried = mesh.invoke(3, {"op": "output", "branch": 30})
            self.assertEqual((carried["trace"], carried["checkpoint"]),
                             (finished["trace"], finished["checkpoint"]))
            archive = mesh.invoke(2, {"op": "root-info", "root": 56})["archive"]
            self.assertEqual([(q["world"], q["cut"]["version"]) for q in archive["quanta"]], [(1, 0), (2, 1)])
            self.assertTrue(mesh.carry_script(1, 10, 55, 2, 20)["duplicate"])
            self.assertEqual(mesh.invoke(2, {"op": "inspect", "branch": 20})["revision"], 1)
        with closing(Store(self.paths[1], 1, NativeKernel())) as store:
            archive["quanta"][0]["receipt"] = "incorrect"
            with self.assertRaisesRegex(ValueError, "native receipt"):
                store.turn({"op": "install-script", "branch": 31, "archive": archive})


if __name__ == "__main__":
    unittest.main()
