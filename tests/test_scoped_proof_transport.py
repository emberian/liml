"""A carried survey return can reuse its old Candle proof and ask just for a new case."""

from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from candle import common, transport
from examples.scoped_family import FAMILY, WEST_FACT, policy, set_cut, step, survey_return
from runtime import json_words, scoped_ground_origins as origins
from runtime.mesh import Mesh, local_member
from runtime.scoped_warrant_trace import TraceGap, receipt_id, trace_case


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class ScopedProofTransport(unittest.TestCase):
    def test_recut_reuses_one_case_and_reauthorizes_the_other_after_restart(self):
        issuer, owner, donor, final_owner = 71, 72, 73, 74
        original, covered, growing, root, catalog = 1, 3, 4, 61, 12
        witness = WEST_FACT[-1]
        old_cases, added_case = [[41, [witness]]], [53, [1, witness]]
        new_cases = [*old_cases, added_case]
        edition = [*FAMILY[:2], 1, [*FAMILY[3], [53, *FAMILY[3][0][1:]]]]

        def grants(cases):
            return dict(policy(), proof_rules=[{"ground": WEST_FACT[:2], "provider": {"world": donor, "root": catalog},
                                                "cases": cases}])

        with TemporaryDirectory() as directory:
            worker = str(native_worker())
            members = {w: local_member(w, Path(directory) / f"{w}.sqlite") for w in (issuer, owner, donor, final_owner)}
            for member in members.values():
                member["argv"].extend(["--kernel", worker])
            replay = policy(WEST_FACT)
            with Mesh(members) as mesh:
                mesh.invoke(donor, {"op": "publish-witnesses", "root": catalog, "candidates": [witness]})
                parked = survey_return(mesh, issuer, original, 0, grants(old_cases))
                old = mesh.send_scoped_ground(issuer, original, parked["ticket"], WEST_FACT)
                original_proof = mesh.receive_scoped_ground(old)
                self.assertEqual(original_proof["claim"]["cases"], old_cases)
                # Seal before consuming the funded return, so both recipients receive a pending call.
                left = mesh.carry_scoped(issuer, original, root, owner, covered,
                                         replay_policy=replay, live_policy=grants(old_cases))
                right = mesh.carry_scoped(issuer, original, root, owner, growing,
                                          replay_policy=replay, live_policy=grants(new_cases))
                self.assertEqual(left["pending"], right["pending"])

            # No process for either the donor or the originating vat exists here.
            with Mesh({owner: members[owner]}) as mesh:
                # The proof rule still covers label 41, but this live cut refuses the parked call itself.
                call_grant = next(item for item in parked["grants"] if item[0] == "call")
                denied = set_cut(mesh, owner, covered, left, replay, dict(grants(old_cases), exceptions=[call_grant]))
                blocked = mesh.send_scoped_transport(owner, covered, denied["ticket"], WEST_FACT)
                with self.assertRaisesRegex((ValueError, RuntimeError), "grant refused"):
                    mesh.receive_scoped_transport(blocked)
                self.assertEqual(mesh.invoke(owner, {"op": "reopen-scoped", "branch": covered}), denied)
                left = set_cut(mesh, owner, covered, denied, replay, grants(old_cases))
                token = mesh.send_scoped_transport(owner, covered, left["ticket"], WEST_FACT)
                projected = mesh.receive_scoped_transport(token)
                self.assertEqual((projected["reused"], projected["requested"]), ([41], []))
                self.assertEqual(projected["claim"]["cases"], old_cases)
                self.assertNotEqual(projected["claim"]["scope"], original_proof["claim"]["scope"])
                self.assertEqual(step(mesh, owner, covered, projected)["status"], "answered")
                waiting = step(mesh, owner, growing, right, edition=edition)
                self.assertEqual(waiting["event"]["missing"], [WEST_FACT])
                self.assertEqual(waiting["event"]["claims"], [[41, *WEST_FACT], [53, *WEST_FACT]])

            with Mesh({owner: members[owner], donor: members[donor]}) as mesh:
                obsolete = mesh.send_scoped_transport(owner, growing, waiting["ticket"], WEST_FACT)
                withdrawn = set_cut(mesh, owner, growing, waiting, replay, policy())
            with Mesh({owner: members[owner], donor: members[donor]}) as mesh:
                with self.assertRaisesRegex((ValueError, RuntimeError), "authority changed"):
                    mesh.receive_scoped_transport(obsolete)
                self.assertEqual(mesh.invoke(owner, {"op": "reopen-scoped", "branch": growing}), withdrawn)
                paid = set_cut(mesh, owner, growing, withdrawn, replay, grants(new_cases))
                pending = mesh.send_scoped_transport(owner, growing, paid["ticket"], WEST_FACT)
            with Mesh({owner: members[owner], donor: members[donor]}) as mesh:
                result = mesh.receive_scoped_transport(pending)
                self.assertEqual(result["status"], "ground-admitted")
                self.assertEqual((result["reused"], result["requested"]), ([41], [53]))
                self.assertEqual(result["claim"]["cases"], new_cases)
                checked = common.verify(**result["claim"], witness=witness, certificate=result["proof"])
                self.assertEqual(checked, result["event_sha256"])
                self.assertEqual(mesh.receive_scoped_transport(pending), dict(result, duplicate=True))

            # The supplier's own durable offers establish what crossed the network.
            with closing(sqlite3.connect(Path(directory) / f"{donor}.sqlite")) as database:
                offers = [json_words.loads(row[0]) for row in database.execute(
                    "SELECT reply FROM witness_answers WHERE caller=? AND branch=?",
                    (str(owner), str(growing)))]
            self.assertTrue(offers)
            self.assertTrue(all(offer["question"]["claim"]["cases"] == [added_case] for offer in offers))
            self.assertTrue(all(offer["question"]["claim"]["scope"][:2] == [54, 2] for offer in offers))
            leaves = {node["event_sha256"] for node in result["proof"]["nodes"] if "picks" in node}
            self.assertIn(original_proof["event_sha256"], leaves)
            self.assertTrue(any(offer["proof"]["event_sha256"] in leaves for offer in offers))

            with Mesh({owner: members[owner], final_owner: members[final_owner]}) as mesh:
                restored = mesh.invoke(owner, {"op": "reopen-scoped", "branch": growing})
                self.assertEqual(restored["ticket"], result["ticket"])
                forwarded = mesh.carry_scoped(owner, growing, 62, final_owner, 5,
                                              replay_policy=replay, live_policy=grants(new_cases))
                archive = mesh.invoke(owner, {"op": "root-info", "root": 62})["archive"]
                self.assertEqual(archive["parent"], right["ticket"]["origin"])
                by_event = {row["proof"]["event_sha256"]: row for row in archive["ground_origins"]}
                original_origin = by_event[original_proof["event_sha256"]]
                current_origin = by_event[result["event_sha256"]]
                old_route = original_origin["route"]
                self.assertEqual([(hop["world"], hop["branch"], hop["root"]) for hop in old_route],
                                 [(issuer, original, root), (owner, growing, 62)])
                self.assertEqual(current_origin["source"], forwarded["ticket"]["origin"])
                self.assertEqual(current_origin["proof"]["profile"], transport.PROFILE)
                self.assertEqual(current_origin["derivation"]["sources"], [receipt_id(original_origin)])
                residual = next(offer for offer in offers if offer["question"]["slot"] == pending["slot"])
                self.assertEqual(current_origin["derivation"]["residual"],
                                 receipt_id({"claim": residual["question"]["claim"], "proof": residual["proof"]}))
                history = archive["ground_origins"]
                subject = receipt_id(current_origin)
                for label, expected in [(41, [(issuer, 41, 0), (owner, 41, 0)]), (53, [(owner, 53, 1)])]:
                    trace = trace_case(history, subject, label)
                    self.assertEqual([(s.world, s.label, s.alternative) for s in trace.steps], expected)

                changed = deepcopy(archive)
                record = next(r for r in changed["ground_origins"] if receipt_id(r) == subject)
                record["derivation"]["sources"] = [subject]
                with self.assertRaisesRegex(ValueError, "source unavailable"):
                    origins.validate(changed)
                del record["derivation"]
                origins.validate(changed)
                self.assertEqual(trace_case(changed["ground_origins"], subject, 41),
                                 TraceGap(subject, 41, "missing-derivation"))

                # On an upgrade, an old local job has its inputs but may have
                # already exposed a trace gap. Reopening keeps that answer.
                with closing(sqlite3.connect(Path(directory) / f"{owner}.sqlite")) as live_db, \
                     closing(sqlite3.connect(":memory:")) as legacy:
                    live_db.backup(legacy)
                    key = str(growing), pending["slot"]
                    job, = legacy.execute("SELECT job FROM scoped_ground_transports WHERE branch=? AND slot=?", key).fetchone()
                    saved = json_words.loads(job)
                    del saved["derivation_format"]
                    legacy.execute("UPDATE scoped_ground_transports SET job=? WHERE branch=? AND slot=?",
                                   (json_words.dumps(saved), *key))
                    records = origins._records(SimpleNamespace(db=legacy), str(growing))
                    self.assertIsNone(next(meta for _, _, proof, meta in records
                                           if proof["event_sha256"] == result["event_sha256"]))
                answer = step(mesh, owner, growing, restored)
                self.assertEqual(answer["event"]["proof"]["claims"], [[41, *WEST_FACT], [53, *WEST_FACT]])
                self.assertEqual(answer["event"]["row"], parked["event"]["row"])
                called = step(mesh, owner, growing, answer)
                self.assertEqual(called["event"]["question"][-1], witness)
                measured = step(mesh, owner, growing, called)
                self.assertEqual(step(mesh, owner, growing, measured)["event"]["value"], witness + 1)

            with Mesh({final_owner: members[final_owner]}) as mesh:
                cold = mesh.invoke(final_owner, {"op": "reopen-scoped", "branch": 5})
                self.assertEqual(cold, forwarded)
                request = mesh.send_scoped_transport(final_owner, 5, cold["ticket"], WEST_FACT)
                self.assertFalse(request["remote"])
                reproved = mesh.receive_scoped_transport(request)
                self.assertEqual((reproved["reused"], reproved["requested"]), ([41, 53], []))
                self.assertIn(result["event_sha256"], [node["event_sha256"] for node in reproved["proof"]["nodes"]])
                self.assertEqual(step(mesh, final_owner, 5, reproved)["event"]["proof"]["claims"],
                                 answer["event"]["proof"]["claims"])


if __name__ == "__main__":
    unittest.main()
