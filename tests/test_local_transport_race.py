"""A local composition may cross a crash or a concurrent clock change."""
from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from examples.transport_witness import (
    BUILDER, HISTORY, RELEASE, extend, fill, members_at, prepare, refoliate, state,
)
from runtime import witness_transport
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class LocalTransportRaceTests(unittest.TestCase):
    def test_interrupted_local_job_restarts_and_loses_a_race_to_a_birth(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            original = prepare(mesh)
            refoliate(mesh, 41, HISTORY, clock=2)
            db = Path(directory) / f"{RELEASE}.sqlite"
            request = {"op": "tick", "branch": BUILDER}
            with closing(Store(db, RELEASE, NativeKernel())) as first:
                with patch.object(witness_transport, "replay", side_effect=RuntimeError("interrupted")):
                    with self.assertRaisesRegex(RuntimeError, "interrupted"):
                        first.turn(request)
            pending = state(mesh)["witness_pending"]
            self.assertEqual(pending["question"]["claim"]["cases"], [])
            self.assertEqual(pending["transport"]["source_event_sha256"], original["event_sha256"])
            replay = witness_transport.replay

            def after_replay(inputs):
                proof = replay(inputs)
                extend(mesh, HISTORY + 1)
                refoliate(mesh, 42, HISTORY + 1, clock=3)
                return proof

            with closing(Store(db, RELEASE, NativeKernel())) as restored:
                with patch.object(witness_transport, "replay", after_replay):
                    result = restored.turn(request)
            self.assertEqual((result["op"], result["reason"]), ("witness-stale", "scope"))
            self.assertEqual(fill(mesh), original)
            self.assertIsNone(state(mesh)["witness_pending"])
            ticket = mesh.send_witness(RELEASE, BUILDER)
            issued = state(mesh)["witness_pending"]["question"]
            self.assertEqual([row[0] for row in issued["claim"]["cases"]], [13])
            self.assertEqual(mesh.receive_witness(ticket)["op"], "witness-filled")
