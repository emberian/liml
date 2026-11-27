"""A residual proof has one cut and one ticket. Its witness confers no write right."""

from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from examples.resident_query import Custodian
from examples.transport_witness import (
    BUILDER, CANDIDATE, HISTORY, KEY, REGISTRY, RELEASE, extend, members_at, prepare, refoliate, state,
)
from runtime import witness_transport
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


def recall(directory, ticket):
    with Custodian(Path(directory) / f"{REGISTRY}.sqlite", REGISTRY) as registry:
        return registry.call("recall-witness", caller=RELEASE, branch=BUILDER, slot=ticket["slot"])


@unittest.skipUnless(common.configured(), "requires a configured Candle verifier")
class TransportRaceTests(unittest.TestCase):
    def test_current_cut_is_rechecked_after_composed_kernel_proof_returns(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            historical = prepare(mesh)
            extend(mesh, HISTORY + 1)
            refoliate(mesh, 41, HISTORY + 1)
            ticket = mesh.send_witness(RELEASE, BUILDER)
            reply = recall(directory, ticket)
            replay = witness_transport.replay

            def reclock_after_replay(inputs):
                checked = replay(inputs)
                self.assertEqual(checked["profile"], "common-transport-v1")
                # The same three cases and candidate survive this new clock;
                # the target sequent accepted above still belongs to the old one.
                refoliate(mesh, 42, HISTORY + 1, clock=3)
                return checked

            with closing(Store(Path(directory) / f"{RELEASE}.sqlite", RELEASE, NativeKernel())) as owner:
                with patch.object(witness_transport, "replay", reclock_after_replay):
                    stale = owner.turn(dict(op="deliver-witness", branch=BUILDER, reply=reply))
            self.assertEqual((stale["op"], stale["reason"]), ("witness-stale", "scope"))
            self.assertNotEqual(stale["claim"]["scope"], reply["question"]["claim"]["scope"])
            self.assertEqual([r[0] for r in stale["claim"]["cases"]], [11, 12, 13])
            current = state(mesh)
            self.assertEqual(current["holes"][0]["fill"], historical)
            archived = next(e for e in current["events"] if e["op"] == "witness-stale")
            self.assertEqual(archived["verified_event"], archived["transport_certificate"]["event_sha256"])
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))

    def test_wrong_cut_residual_leaves_slot_open_and_valid_proof_cannot_restore_grant(self):
        with TemporaryDirectory() as directory, Mesh(members_at(directory)) as mesh:
            historical = prepare(mesh)
            extend(mesh, HISTORY + 1)
            refoliate(mesh, 41, HISTORY + 1)
            ticket = mesh.send_witness(RELEASE, BUILDER)
            waiting = state(mesh)
            offer = recall(directory, ticket)
            claim = offer["question"]["claim"]
            self.assertEqual([row[0] for row in claim["cases"]], [13])
            self.assertEqual(offer["witness"], CANDIDATE)
            previous_scope = historical["question"]["claim"]["scope"]
            self.assertNotEqual(previous_scope, claim["scope"])
            # This is an actual theorem of exactly the same case and candidate.
            # Only the cut differs. It arrives in the otherwise correct envelope.
            wrong = common.prove(previous_scope, claim["cases"], CANDIDATE)
            with closing(Store(Path(directory) / f"{RELEASE}.sqlite", RELEASE, NativeKernel())) as owner:
                with self.assertRaisesRegex(ValueError, "scope"):
                    owner.turn(dict(op="deliver-witness", branch=BUILDER, reply=dict(offer, proof=wrong)))
                # Platform 13 accepts 19 too. A valid current-cut proof for 19
                # cannot extend the screenshot's common witness of 23.
                other = common.prove(claim["scope"], claim["cases"], 19)
                with self.assertRaisesRegex(ValueError, "candidate"):
                    owner.turn(dict(op="deliver-witness", branch=BUILDER,
                                    reply=dict(offer, witness=19, proof=other)))
            current = state(mesh)
            self.assertEqual(current["witness_pending"], waiting["witness_pending"])
            self.assertEqual(current["holes"][0]["fill"], historical)
            self.assertEqual(current["pc"], waiting["pc"])

            self.assertEqual(mesh.receive_witness(ticket)["witness"], CANDIDATE)
            repaired = state(mesh)["holes"][0]["fill"]
            self.assertEqual([row[0] for row in repaired["claim"]["cases"]], [11, 12, 13])
            for op in ("revoke", "grant"):
                mesh.invoke(RELEASE, {"op": op, "branch": BUILDER, "key": KEY})
            result = mesh.advance(RELEASE, BUILDER)
            self.assertEqual((result["op"], result["reason"]), ("refused", "revoked"))
            self.assertEqual(state(mesh)["holes"][0]["fill"], repaired)
            self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))

    def test_late_residual_after_restart_cannot_fill_or_erase_replacement(self):
        with TemporaryDirectory() as directory:
            members = members_at(directory)
            with Mesh(members) as mesh:
                historical = prepare(mesh)
                extend(mesh, HISTORY + 1)
                refoliate(mesh, 41, HISTORY + 1)
                old = mesh.send_witness(RELEASE, BUILDER)
            # Both vats and the router are new processes. A second birth
            # supersedes the outstanding request, whose reply is still durable.
            with Mesh(members) as mesh:
                extend(mesh, HISTORY + 2)
                refoliate(mesh, 42, HISTORY + 2)
                new = mesh.send_witness(RELEASE, BUILDER)
                self.assertGreater(new["slot"], old["slot"])
                pending = state(mesh)["witness_pending"]
                self.assertEqual([row[0] for row in pending["question"]["claim"]["cases"]], [13, 14])
                late = mesh.receive_witness(old)
                self.assertEqual((late["op"], late["reason"]), ("witness-stale", "superseded"))
                self.assertFalse(late["duplicate"])
                self.assertEqual(mesh.receive_witness(old), dict(late, duplicate=True))
                current = state(mesh)
                self.assertEqual(current["witness_pending"], pending)
                self.assertEqual(current["holes"][0]["fill"], historical)
                archived = [e for e in current["events"] if e["op"] == "witness-stale"]
                self.assertEqual(len(archived), 1)
                self.assertEqual(archived[0]["question"]["slot"], old["slot"])
                self.assertEqual(archived[0]["verified_event"], archived[0]["certificate"]["event_sha256"])
                self.assertIsNone(mesh.invoke(RELEASE, {"op": "target", "key": KEY}))
                self.assertEqual(mesh.receive_witness(new)["witness"], CANDIDATE)
                self.assertEqual(mesh.advance(RELEASE, BUILDER)["target"]["value"], CANDIDATE)


if __name__ == "__main__":
    unittest.main()
