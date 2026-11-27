"""Concurrent clients of a custodian receive their own response."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile
from threading import Barrier
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.mesh import Mesh, local_member


class MeshTests(unittest.TestCase):
    def test_shared_pipes_keep_questions_paired_with_answers(self):
        with tempfile.TemporaryDirectory() as path, Mesh({
            w: local_member(w, Path(path) / f"{w}.db") for w in (10, 20)
        }) as mesh:
            ids = range(6)
            mesh.invoke(20, {"op": "publish", "root": 5, "entries": [[1, i, 100 + i] for i in ids]})
            ready = Barrier(len(ids))

            def read(i):
                step = {"ask": {"world": 20, "root": 5, "method": 1, "arg": i}}
                mesh.invoke(10, {"op": "start", "branch": i, "program": [step]})
                ready.wait(timeout=20)
                return mesh.advance(10, i)["statement"]

            with ThreadPoolExecutor(max_workers=len(ids)) as clients:
                rows = list(clients.map(read, ids))
            for i, row in zip(ids, rows):
                self.assertEqual(row, [10, i, 0, 20, 5, 1, i, 100 + i])


if __name__ == "__main__":
    unittest.main()
