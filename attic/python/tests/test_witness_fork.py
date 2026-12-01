"""A fork carries the screenshot but owes its own scoped proof and write authority."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.witness_hole import BUILDER, KEY, RELEASE, members_at, merge_platforms, start_release
from runtime.mesh import Mesh


@unittest.skipUnless(configured(), "requires a configured Candle verifier")
class ForkedHoleTests(unittest.TestCase):
    def test_revocation_ends_a_refresh_before_contacting_the_provider_again(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            start_release(mesh)
            merge_platforms(mesh, 40, [11, 12])
            self.assertEqual(mesh.advance(RELEASE, BUILDER)["witness"], 17)
            merge_platforms(mesh, 41, [11, 12, 13])
            ticket = mesh.send_witness(RELEASE, BUILDER)
            mesh.invoke(RELEASE, {"op": "revoke", "branch": BUILDER, "key": KEY})
            refused = mesh.invoke(RELEASE, {"op": "tick", "branch": BUILDER})
            self.assertEqual((refused["op"], refused["reason"]), ("refused", "revoked"))
            late = mesh.receive_witness(ticket)
            self.assertEqual((late["op"], late["reason"]), ("witness-stale", "superseded"))
            state = mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})
            self.assertIsNone(state["witness_pending"])
            self.assertEqual(state["holes"][0]["fill"]["witness"], 17)
            self.assertEqual(state["proposal"]["outcome"], refused)
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))

    def test_pending_common_witness_reissues_and_grant_stays_at_parent(self):
        child = BUILDER + 1
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            start_release(mesh)
            merge_platforms(mesh, 40, [11, 12])
            parent_ticket = mesh.send_witness(RELEASE, BUILDER)
            mesh.invoke(RELEASE, {"op": "fork", "branch": BUILDER, "child": child})
            mesh.invoke(RELEASE, {"op": "grant", "branch": child, "key": KEY})
            child_ticket = mesh.send_witness(RELEASE, child)

            def inspect(branch):
                return mesh.invoke(RELEASE, {"op": "inspect", "branch": branch})

            parent = inspect(BUILDER)["witness_pending"]["question"]
            fork = inspect(child)["witness_pending"]["question"]
            self.assertEqual((parent["slot"], parent["claim"]["cases"]),
                             (fork["slot"], fork["claim"]["cases"]))
            self.assertNotEqual(parent["claim"]["scope"], fork["claim"]["scope"])
            self.assertEqual(mesh.receive_witness(child_ticket)["witness"], 17)
            child_refusal = mesh.advance(RELEASE, child)
            self.assertEqual((child_refusal["op"], child_refusal["reason"]), ("refused", "identity"))
            self.assertEqual(inspect(BUILDER)["witness_pending"]["question"], parent)
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))

            # Parent obtains the proof it actually requested. Regranting its
            # capability after issue still cannot revive the captured generation.
            mesh.invoke(RELEASE, {"op": "revoke", "branch": BUILDER, "key": KEY})
            mesh.invoke(RELEASE, {"op": "grant", "branch": BUILDER, "key": KEY})
            self.assertEqual(mesh.receive_witness(parent_ticket)["witness"], 17)
            parent_refusal = mesh.advance(RELEASE, BUILDER)
            self.assertEqual((parent_refusal["op"], parent_refusal["reason"]), ("refused", "revoked"))
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))


if __name__ == "__main__":
    unittest.main()
