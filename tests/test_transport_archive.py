"""Reintroduce a previously culled case from the durable proof archive."""

from contextlib import closing
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from examples.spatial_view import read_scene
from examples.transport_witness import (
    BUILDER, CANDIDATE, HISTORY, REGISTRY, RELEASE, extend, fill, members_at, prepare, refoliate, state,
)
from runtime.mesh import Mesh


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class TransportArchiveTests(unittest.TestCase):
    def test_archived_case_returns_offline_and_only_a_genuine_birth_needs_a_receipt(self):
        with TemporaryDirectory() as directory:
            members = members_at(directory)
            with Mesh(members) as mesh:
                original = prepare(mesh)
                refoliate(mesh, 41, HISTORY, clock=2, cases=[11])
                self.assertEqual(mesh.advance(RELEASE, BUILDER)["op"], "witness-transported")
                culled = fill(mesh)
                self.assertEqual([r[0] for r in culled["claim"]["cases"]], [11])

            # Both vats have stopped. A new owner process must recover case 12
            # while its provider is unreachable and its immediate proof omits 12.
            with Mesh({RELEASE: members[RELEASE]}) as offline:
                refoliate(offline, 42, HISTORY, clock=3)
                self.assertEqual(offline.advance(RELEASE, BUILDER)["op"], "witness-transported")
                restored = fill(offline)
                self.assertEqual(restored["transport"]["residual"], [])
                self.assertEqual(restored["transport"]["carried"], [11, 12])
                nodes = restored["proof"]["nodes"]
                goal = nodes[-1]
                self.assertEqual(goal["claim"], restored["claim"])
                self.assertEqual([r[0] for r in goal["claim"]["cases"]], [11, 12])
                parent, row = goal["from"][1]
                self.assertEqual(nodes[parent]["event_sha256"], original["event_sha256"])
                self.assertEqual(nodes[parent]["claim"]["cases"][row], goal["claim"]["cases"][1])
                self.assertNotEqual(original["event_sha256"], restored["event_sha256"])
                self.assertEqual(restored["witness"], CANDIDATE)
                self.assertEqual(state(offline)["holes"][0]["status"], "filled")

                # The spatial readout follows each case's chosen proof parent.
                # The preceding cut covers 11, whereas 12 needs the older receipt.
                journal = Path(directory) / f"{RELEASE}.sqlite"
                restored_frame = read_scene(journal, BUILDER)["frames"][-1]
                display = {node["id"]: node for node in restored_frame["nodes"]}
                self.assertEqual(display["11"]["source"], culled["event_sha256"])
                self.assertEqual(display["12"]["source"], original["event_sha256"])
                for eid in ("11", "12"):
                    self.assertEqual(display[eid]["status"], "carried")
                    self.assertEqual(display[eid]["proof"], restored["event_sha256"])

                # Hide 12 again so the next change has both a returning case
                # and a genuine birth in the very same destination fiber.
                refoliate(offline, 43, HISTORY, clock=4, cases=[11])
                self.assertEqual(offline.advance(RELEASE, BUILDER)["op"], "witness-transported")

            with Mesh(members) as mesh:
                extend(mesh, HISTORY + 1)
                refoliate(mesh, 44, HISTORY + 1, clock=5)
                ticket = mesh.send_witness(RELEASE, BUILDER)
                request = state(mesh)["witness_pending"]["question"]
                self.assertEqual([r[0] for r in request["claim"]["cases"]], [13])
                self.assertEqual(request["candidate"], CANDIDATE)
                result = mesh.receive_witness(ticket)
                self.assertEqual(result["transport"]["carried"], [11, 12])
                self.assertEqual(result["transport"]["residual"], [13])
                self.assertEqual(mesh.advance(RELEASE, BUILDER)["target"]["value"], CANDIDATE)
            db = Path(directory) / f"{REGISTRY}.sqlite"
            with closing(sqlite3.connect(db)) as registry:
                answered = registry.execute("SELECT COUNT(*) FROM witness_answers").fetchone()[0]
                self.assertEqual(answered, 2)  # Original receipt and birth only.


if __name__ == "__main__":
    unittest.main()
