"""A valid Candle result can arrive just as another owner changes the live clock."""

from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from examples.resident_query import Custodian
from examples.witness_hole import (
    BUILDER, KEY, REGISTRY, RELEASE, deployment_class, members_at, merge_platforms, start_release,
)
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


@unittest.skipUnless(common.configured(), "requires the real Candle prover")
class WitnessInterleavingTests(unittest.TestCase):
    def test_refoliation_committed_after_kernel_replay_prevents_stale_fill(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            start_release(mesh)
            merge_platforms(mesh, 40, [11, 12])
            ticket = mesh.send_witness(RELEASE, BUILDER)
            with Custodian(Path(directory) / f"{REGISTRY}.sqlite", REGISTRY) as registry:
                reply = registry.call("recall-witness", caller=RELEASE, branch=BUILDER, slot=ticket["slot"])
            self.assertEqual(reply["witness"], 17)

            owner_db = Path(directory) / f"{RELEASE}.sqlite"
            with closing(Store(owner_db, RELEASE, NativeKernel())) as receiver:
                replay = common.verify

                def verify_then_change_clock(*args):
                    digest = replay(*args)
                    self.assertEqual(digest, reply["proof"]["event_sha256"])
                    # This runs in the other owner's process. A write lock
                    # held across verification would prevent it from returning.
                    view = merge_platforms(mesh, 41, [11, 12, 13])
                    self.assertEqual(deployment_class(view), [11, 12, 13])
                    return digest

                with patch.object(common, "verify", verify_then_change_clock):
                    result = receiver.turn({"op": "deliver-witness", "branch": BUILDER, "reply": reply})

            self.assertEqual((result["op"], result["duplicate"]), ("witness-stale", False))
            self.assertEqual([event for event, _ in result["claim"]["cases"]], [11, 12, 13])
            self.assertEqual(mesh.receive_witness(ticket), dict(result, duplicate=True))
            state = mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})
            self.assertIsNone(state["holes"][0]["fill"])
            self.assertEqual(state["pc"], state["holes"][0]["pc"])
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))
            recorded = [event for event in state["events"] if event["op"] == "witness-stale"]
            self.assertEqual([event["verified_event"] for event in recorded], [reply["proof"]["event_sha256"]])


if __name__ == "__main__":
    unittest.main()
