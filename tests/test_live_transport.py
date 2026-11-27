"""Two routes out of the same parked vat must justify the same final release."""

from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common
from examples.transport_witness import (
    BUILDER, CANDIDATE, HISTORY, MAKER, REGISTRY, RELEASE, extend, fill, members_at,
    prepare, refoliate, run, state,
)
from runtime.mesh import Mesh
from runtime.witness_transport import certified_claim


@unittest.skipUnless(common.configured(), "requires the real Candle verifier")
class LiveTransportTests(unittest.TestCase):
    def test_emitted_resident_changes_its_own_clock_and_repairs_only_the_births(self):
        with TemporaryDirectory() as directory:
            report = run(directory)
            members = members_at(directory)
            with Mesh(members) as mesh:
                release = state(mesh)
                emitted = mesh.invoke(REGISTRY, dict(op="output", branch=MAKER))
        policy = emitted["program"][2]["await-common"]["transport"]
        self.assertEqual(policy, release["program"][2]["await-common"]["transport"])
        self.assertEqual([view["actor"] for view in release["events"] if view["op"] == "view"],
                         [BUILDER] * 3)
        self.assertEqual(release["proposal"]["historical"]["members"], [11, 12])
        self.assertEqual([view["current"]["history"] for view in release["events"]
                          if view["op"] == "view"], [100, 101, 102])
        self.assertEqual(report["clock"]["carried"], [11, 12])
        self.assertEqual(report["clock"]["residual"], [])
        self.assertEqual(report["clock"]["source_event_sha256"], report["original"])
        self.assertNotEqual(report["clock"]["theorem"], report["original"])
        self.assertEqual([(step["candidate"], step["carried"], step["requested"], step["residual"])
                          for step in report["growth"]],
                         [(23, [11, 12], [13], [13]), (23, [11, 12, 13], [14], [14])])
        requests = [event["question"] for event in release["events"] if event["op"] == "ask-witness"]
        self.assertEqual([[r[0] for r in q["claim"]["cases"]] for q in requests], [[11, 12], [13], [14]])
        final = release["holes"][0]["fill"]
        self.assertEqual(report["target"]["value"], CANDIDATE)
        self.assertEqual(report["target"]["witness_citations"][0]["event_sha256"], final["event_sha256"])
        original_leaf = final["proof"]["nodes"][0]
        self.assertEqual(original_leaf["event_sha256"], report["original"])
        self.assertEqual(original_leaf["claim"], requests[0]["claim"])

    def test_equal_present_theorems_have_different_continuations_when_the_registry_is_offline(self):
        with TemporaryDirectory() as directory:
            warm, cold = (Path(directory) / name for name in ("visited", "unvisited"))
            warm.mkdir()
            with Mesh(members_at(warm)) as mesh:
                prepare(mesh)
                extend(mesh, HISTORY + 1)
            shutil.copytree(warm, cold)
            at_meeting = []
            for path in (warm, cold):
                with Mesh(members_at(path)) as mesh:
                    if path == warm:
                        # Only this run ever observed platform 13 at its own leaf.
                        refoliate(mesh, 40, HISTORY + 1)
                        self.assertEqual(mesh.advance(RELEASE, BUILDER)["op"], "witness-filled")
                    refoliate(mesh, 41, HISTORY + 1, clock=3, cases=[11, 12])
                    self.assertEqual(mesh.advance(RELEASE, BUILDER)["op"], "witness-transported")
                    at_meeting.append(fill(mesh))
            self.assertEqual(certified_claim(at_meeting[0]), certified_claim(at_meeting[1]))
            self.assertEqual(at_meeting[0]["event_sha256"], at_meeting[1]["event_sha256"])
            self.assertEqual(at_meeting[0]["witness"], at_meeting[1]["witness"])

            for path in (warm, cold):
                with Mesh({RELEASE: members_at(path)[RELEASE]}) as offline:
                    refoliate(offline, 42, HISTORY + 1, clock=4)
                    if path == warm:
                        resumed = offline.advance(RELEASE, BUILDER)
                        self.assertEqual(resumed["op"], "witness-transported")
                        self.assertEqual(resumed["transport"]["residual"], [])
                        warm_fill = fill(offline)
                    else:
                        waiting = offline.invoke(RELEASE, dict(op="tick", branch=BUILDER))
                        self.assertEqual(waiting["op"], "ask-witness")
                        self.assertEqual(waiting["question"]["claim"]["cases"], [[13, [19, 23]]])
            with Mesh(members_at(cold)) as mesh:
                self.assertEqual(mesh.advance(RELEASE, BUILDER)["op"], "witness-filled")
                self.assertEqual(fill(mesh)["event_sha256"], warm_fill["event_sha256"])

    def test_composed_routes_replay_to_the_identical_final_candle_export(self):
        with TemporaryDirectory() as directory:
            first, second = (Path(directory) / name for name in ("staged", "direct"))
            first.mkdir()
            with Mesh(members_at(first)) as mesh:
                original = prepare(mesh)
            # Identical owner, hole, candidate and departure scope on both routes.
            # Copy closed journals; independently continue each snapshot.
            shutil.copytree(first, second)
            outcomes = []
            for path, cuts in ((first, (101, 102)), (second, (102,))):
                with Mesh(members_at(path)) as mesh:
                    for history in (101, 102):
                        extend(mesh, history)
                    for history in cuts:
                        refoliate(mesh, history, history)
                        result = mesh.advance(RELEASE, BUILDER)
                        self.assertEqual(result["op"], "witness-filled")
                    current = fill(mesh)
                    requests = [e["question"]["claim"]["cases"] for e in state(mesh)["events"]
                                if e["op"] == "ask-witness"]
                    outcomes.append((current, [[r[0] for r in cases] for cases in requests]))
            (staged, stage_asks), (direct, direct_asks) = outcomes
            self.assertEqual(stage_asks, [[11, 12], [13], [14]])
            self.assertEqual(direct_asks, [[11, 12], [13, 14]])
            self.assertEqual(staged["witness"], direct["witness"])
            self.assertEqual(certified_claim(staged), certified_claim(direct))
            self.assertNotEqual(staged["proof"]["nodes"], direct["proof"]["nodes"])
            self.assertEqual(staged["event_sha256"], direct["event_sha256"])
            # Replay both portable recipes and the departure theorem offline after
            # both meshes close. Equal final kernel exports witness endpoint equality.
            claim = certified_claim(staged)
            def kernel_export(receipt):
                return common.replay(claim["scope"], claim["cases"], CANDIDATE, receipt["proof"])
            self.assertEqual(kernel_export(staged), kernel_export(direct))
            departure = certified_claim(original)
            self.assertEqual(common.verify(departure["scope"], departure["cases"],
                                           CANDIDATE, original["proof"]), original["event_sha256"])


if __name__ == "__main__":
    unittest.main()
