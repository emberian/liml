"""Concurrent clients of a custodian receive their own response."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sys
import tempfile
from threading import Barrier
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.mesh import Mesh, local_member
from runtime import hole_provider
from runtime.resident import Store


class MeshTests(unittest.TestCase):
    def test_residual_refusal_binds_the_named_candidate_to_its_intent(self):
        # Only 7 is both in the sealed inventory and accepted by the new case.
        # Refuse both an unstocked value (9) and a stocked, inapplicable one (4).
        claim = {"scope": [2], "cases": [[13, [9, 7]]]}
        q = dict(caller=10, branch=3, slot=1, world=20, root=22, claim=claim, candidate=9)
        with tempfile.TemporaryDirectory() as path:
            db = Path(path) / "producer.sqlite"
            with closing(Store(db, 20, None)) as producer:
                producer.turn({"op": "publish-witnesses", "root": 22, "candidates": [7, 4]})
                for slot, candidate in [(1, 9), (2, 4)]:
                    ticket = dict(q, slot=slot, candidate=candidate)
                    reply = producer.turn({"op": "answer-witness", "question": ticket})
                    self.assertEqual(reply, {"question": ticket, "witness": None, "proof": None})
            with closing(Store(db, 20, None)) as reopened:
                self.assertEqual(hole_provider.answer(reopened, q), hole_provider.recall(reopened, 10, 3, 1))
                with self.assertRaisesRegex(ValueError, "different question"):
                    hole_provider.answer(reopened, dict(q, candidate=7))
                with self.assertRaisesRegex(ValueError, "natural number"):
                    hole_provider.answer(reopened, dict(q, slot=3, candidate=True))

    def test_split_witness_send_cannot_commit_an_unrelated_instruction(self):
        with tempfile.TemporaryDirectory() as path, Mesh({
            10: local_member(10, Path(path) / "owner.db")
        }) as mesh:
            mesh.invoke(10, {"op": "start", "branch": 1, "program": [
                {"put": {"key": 5, "version": 0, "value": 31, "cite": []}}]})
            with self.assertRaises(ValueError):
                mesh.send_witness(10, 1)
            state = mesh.invoke(10, {"op": "inspect", "branch": 1})
            self.assertEqual((state["pc"], state["objects"]), (0, []))
            self.assertEqual(mesh.advance(10, 1)["value"], 31)

    def test_issuer_remembers_empty_inventory_receipt_at_one_intent(self):
        # This path intentionally uses an inventory with no feasible candidate.
        # No theorem is produced; the scope and addressed refusal still persist.
        q = dict(caller=10, branch=3, slot=1, world=20, root=22,
                 claim={"scope": [1], "cases": [[7, [4, 8]], [8, [8]]]})
        with tempfile.TemporaryDirectory() as path:
            db = Path(path) / "producer.sqlite"
            with closing(Store(db, 20, None)) as producer:
                producer.turn({"op": "publish-witnesses", "root": 22, "candidates": [4]})
                reply = producer.turn({"op": "answer-witness", "question": q})
                self.assertEqual(reply, {"question": q, "witness": None, "proof": None})
            with closing(Store(db, 20, None)) as reopened:
                self.assertEqual(hole_provider.recall(reopened, 10, 3, 1), reply)
                self.assertEqual(reopened.turn({"op": "answer-witness", "question": q}), reply)
                with self.assertRaisesRegex(ValueError, "different question"):
                    hole_provider.answer(reopened, dict(q, claim={**q["claim"], "scope": [2]}))
                with self.assertRaisesRegex(ValueError, "immutable root"):
                    reopened.turn({"op": "publish-witnesses", "root": 22, "candidates": [8]})
                reopened.turn({"op": "publish", "root": 23, "entries": [[0, 0, 7]]})
                with self.assertRaisesRegex(ValueError, "witness"):
                    reopened.turn({"op": "answer", "question": [10, 3, 1, 20, 23, 0, 0]})
                ordinary = [10, 3, 2, 20, 23, 0, 0]
                self.assertEqual(reopened.turn({"op": "answer", "question": ordinary}), [*ordinary, 7])
                with self.assertRaisesRegex(ValueError, "ordinary question"):
                    reopened.turn({"op": "answer-witness", "question": dict(q, slot=2)})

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
