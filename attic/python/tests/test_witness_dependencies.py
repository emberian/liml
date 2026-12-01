"""A dependent hole may acquire a different provider, inventory and anchor."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.resident_query import Custodian
from runtime.mesh import Mesh, local_member


OWNER, FIRST_PROVIDER, SECOND_PROVIDER = 10, 17, 23
BUILDER, CLOCK, TARGET = 1, 2, 51


def members(directory):
    return {w: local_member(w, Path(directory) / f"{w}.sqlite") for w in (OWNER, FIRST_PROVIDER, SECOND_PROVIDER)}


def prepare(mesh, *, original_available=True):
    for world, answer in [(FIRST_PROVIDER, 4100), (SECOND_PROVIDER, 4200)]:
        mesh.invoke(world, {"op": "publish", "root": 90, "entries": [[1, 0, 100], [1, 1, answer]]})
    inventories = [(FIRST_PROVIDER, 77, [17, 23]), (SECOND_PROVIDER, 123, [42])]
    if original_available:
        inventories.append((FIRST_PROVIDER, 117, [41]))
    for world, root, candidates in inventories:
        mesh.invoke(world, {"op": "publish-witnesses", "root": root, "candidates": candidates})
    cases = [(1, [17, 23]), (2, [23]), (17, [41]), (23, [42])]
    events = [dict(id=event, time=rank, site=0, group=7, demand=[FIRST_PROVIDER, 90, 1, 0, 100],
                   accepts=choices) for rank, (event, choices) in enumerate(cases, 1)]
    mesh.invoke(OWNER, {"op": "publish-history", "root": 10, "events": events, "edges": []})
    first_choice = {"witness": 0}
    second_choice = {"witness": 1}
    program = [
        {"ask": {"world": FIRST_PROVIDER, "root": 90, "method": 1, "arg": 0}},
        {"stage": {"history": 10, "group": 7, "level": 4, "quantifier": "all",
                   "key": TARGET, "value": 0, "cite": [0]}},
        {"await-common": {"world": FIRST_PROVIDER, "root": 77, "anchor": 1, "cite": []}},
        {"await-common": {"world": first_choice, "anchor": first_choice, "cite": [0],
                          "root": {"add": [first_choice, {"field": [0, "answer"]}]}}},
        {"ask": {"world": first_choice, "root": 90, "method": 1, "arg": 1}},
        {"put": {"key": 0, "version": 0, "value": second_choice, "cite": []}},
        {"regraft": {"value": {"add": [{"field": [1, "answer"]}, second_choice]}, "cite": [1]}},
    ]
    mesh.invoke(OWNER, {"op": "start", "branch": BUILDER, "program": program})
    mesh.invoke(OWNER, {"op": "grant", "branch": BUILDER, "key": TARGET})
    first_read = mesh.advance(OWNER, BUILDER)["statement"]
    mesh.advance(OWNER, BUILDER)
    return first_read, mesh.advance(OWNER, BUILDER)["witness"]


def merge_selector_cases(mesh):
    rank = {"if": [{"eq": [{"event": "id"}, 2]}, 1, {"event": "time"}]}
    mesh.invoke(OWNER, {"op": "start", "branch": CLOCK, "program": [
        {"refoliate": {"target": BUILDER, "level": 4, "rank": rank, "cite": []}}]})
    mesh.invoke(OWNER, {"op": "allow-observer", "branch": BUILDER, "editor": CLOCK})
    mesh.advance(OWNER, CLOCK)


@unittest.skipUnless(configured(), "requires the real Candle prover")
class DependentWitnessTests(unittest.TestCase):
    def test_refresh_readdresses_dependent_hole_and_preserves_answered_reads(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            first_read, selected = prepare(mesh)
            self.assertEqual(selected, 17)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["witness"], 41)
            prior_answer = mesh.advance(OWNER, BUILDER)["statement"]
            self.assertEqual(prior_answer[3:], [FIRST_PROVIDER, 90, 1, 1, 4100])

            # Keep the visible events fixed, merge 1+2, and read only binder 1
            # at the next instruction. The dependency on binder 0 is indirect.
            merge_selector_cases(mesh)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["witness"], 23)
            ticket = mesh.send_witness(OWNER, BUILDER)
            request = mesh.invoke(OWNER, {"op": "tick", "branch": BUILDER})["question"]
            self.assertEqual((request["world"], request["root"], request["claim"]["cases"]),
                             (SECOND_PROVIDER, 123, [[23, [42]]]))
            self.assertEqual(mesh.receive_witness(ticket)["witness"], 42)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["value"], 42)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["target"]["value"], 4142)
            final = mesh.invoke(OWNER, {"op": "inspect", "branch": BUILDER})
            self.assertEqual(final["rows"], [first_read, prior_answer])
            self.assertEqual(sum(e["op"] == "ask" for e in final["events"]), 2)

    def test_abandoned_request_can_reply_after_a_new_provider_takes_over(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            _, selected = prepare(mesh, original_available=False)
            self.assertEqual(selected, 17)
            # The question was durably issued. Its historical producer had
            # no such inventory and could not even return a negative answer.
            with self.assertRaisesRegex(ValueError, "unknown pinned witness inventory"):
                mesh.advance(OWNER, BUILDER)
            obsolete = mesh.invoke(OWNER, {"op": "tick", "branch": BUILDER})["question"]
            old_ticket = {field: obsolete[field] for field in ("caller", "branch", "slot", "world")}
            self.assertEqual((obsolete["world"], obsolete["root"]), (FIRST_PROVIDER, 117))
            merge_selector_cases(mesh)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["witness"], 23)
            new_ticket = mesh.send_witness(OWNER, BUILDER)
            current = mesh.invoke(OWNER, {"op": "tick", "branch": BUILDER})["question"]
            self.assertEqual((current["world"], current["root"]), (SECOND_PROVIDER, 123))
            self.assertNotEqual(old_ticket["slot"], new_ticket["slot"])

            # Now the former provider comes online. Its genuine proof is
            # valid for the original question, and arrives before the new one.
            mesh.invoke(FIRST_PROVIDER, {"op": "publish-witnesses", "root": 117, "candidates": [41]})
            with Custodian(Path(directory) / f"{FIRST_PROVIDER}.sqlite", FIRST_PROVIDER) as provider:
                self.assertEqual(provider.call("answer-witness", question=obsolete)["witness"], 41)
            retired = mesh.receive_witness(old_ticket)
            self.assertEqual((retired["op"], retired["reason"]), ("witness-stale", "superseded"))
            self.assertEqual(mesh.invoke(OWNER, {"op": "tick", "branch": BUILDER})["question"], current)
            self.assertIsNone(mesh.invoke(OWNER, {"op": "target", "key": TARGET}))
            self.assertEqual(mesh.receive_witness(new_ticket)["witness"], 42)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["statement"][3:], [SECOND_PROVIDER, 90, 1, 1, 4200])
            self.assertEqual(mesh.advance(OWNER, BUILDER)["value"], 42)
            self.assertEqual(mesh.advance(OWNER, BUILDER)["target"]["value"], 4242)


if __name__ == "__main__":
    unittest.main()
