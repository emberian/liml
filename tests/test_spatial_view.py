"""The chart projects historical cuts and disclosures from the owner's journal."""

import json
import re
import sqlite3
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples import witness_hole
from examples.spatial_view import read_scene, render_page
from examples.witness_hole import BUILDER, RELEASE, capture, members_at, merge_platforms, resume, start_release
from runtime.mesh import Mesh


def embedded_scene(page):
    match = re.search(r'<script\b(?=[^>]*\bid="scene")(?=[^>]*\btype="application/json")[^>]*>(.*?)</script>',
                      page, re.DOTALL)
    return json.loads(match.group(1))


def nodes_by_id(frame):
    return {node["id"]: node for node in frame["nodes"]}


class SpatialViewTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.journal = self.directory / f"{RELEASE}.sqlite"

    def stage_and_merge(self):
        with Mesh(members_at(self.directory)) as mesh:
            old = start_release(mesh)
            new = merge_platforms(mesh, 40, [11, 12])
        return old, new

    def test_ranks_follow_actual_resident_while_locations_stay_fixed(self):
        old, new = self.stage_and_merge()
        frames = read_scene(self.journal, branch=BUILDER)["frames"]
        first = nodes_by_id(frames[0])
        last = nodes_by_id(frames[-1])
        for expected, actual in ((old, first), (new, last)):
            ranks = dict(expected["ranks"])
            for event in (11, 12, 13):
                self.assertEqual(int(actual[str(event)]["rank"]), ranks[event])
        self.assertNotEqual(first["12"]["rank"], last["12"]["rank"])
        for event in first.keys() & last.keys():
            self.assertEqual((first[event]["x"], first[event]["y"]),
                             (last[event]["x"], last[event]["y"]))

    def test_fork_reads_its_parent_at_the_cited_sequence(self):
        child = BUILDER + 1
        with Mesh(members_at(self.directory)) as mesh:
            original = start_release(mesh)
            mesh.invoke(RELEASE, {"op": "fork", "branch": BUILDER, "child": child})
            merge_platforms(mesh, 40, [11, 12])
        frames = read_scene(self.journal, branch=child)["frames"]
        self.assertEqual([frame["label"] for frame in frames], ["Forked cut"])
        self.assertEqual({int(e): int(n["rank"]) for e, n in nodes_by_id(frames[0]).items()},
                         dict(original["ranks"]))
        self.assertTrue(all("proof" not in n for n in frames[0]["nodes"]))

    def test_restricted_export_only_serializes_admitted_nodes_and_edges(self):
        self.stage_and_merge()
        scene = read_scene(self.journal, branch=BUILDER, allowed={11, 12})
        embedded = embedded_scene(render_page(scene))
        self.assertEqual(embedded, scene)
        full = read_scene(self.journal, branch=BUILDER)
        for frame, original in zip(embedded["frames"], full["frames"], strict=True):
            self.assertEqual(set(nodes_by_id(frame)), {"11", "12"})
            unfiltered = nodes_by_id(original)
            for node in frame["nodes"]:
                self.assertEqual((node["x"], node["y"]),
                                 (unfiltered[node["id"]]["x"], unfiltered[node["id"]]["y"]))
            # All three edges in the fixture originate at hidden event zero.
            self.assertEqual(frame["edges"], [])
            self.assertNotEqual(frame.get("anchor"), "13")
            for node in frame["nodes"]:
                self.assertNotIn("accepts", node)
                self.assertNotIn("claim", node)
                self.assertNotIn("program", node)
                self.assertNotIn("witnesses", node)
        empty = read_scene(self.journal, branch=BUILDER, allowed=set())
        self.assertTrue(empty["frames"])
        for frame in empty["frames"]:
            self.assertEqual(frame["nodes"], [])
            self.assertEqual(frame["edges"], [])

    def test_neighboring_large_ids_survive_json_or_are_omitted_everywhere(self):
        high = 2**53
        omitted = high + 1
        platforms = {11: [1], high: [2], omitted: [3]}
        with patch.dict(witness_hole.PLATFORM_IMAGES, platforms, clear=True):
            with Mesh(members_at(self.directory)) as mesh:
                start_release(mesh)
        all_frames = embedded_scene(render_page(read_scene(self.journal)))["frames"]
        self.assertIn(str(high), nodes_by_id(all_frames[-1]))
        self.assertIn(str(omitted), nodes_by_id(all_frames[-1]))
        encoded = render_page(read_scene(self.journal, allowed={high}))
        self.assertNotIn(str(omitted), encoded)
        for frame in embedded_scene(encoded)["frames"]:
            self.assertEqual(set(nodes_by_id(frame)), {str(high)})
            self.assertFalse(frame["edges"])

    @unittest.skipUnless(configured(), "requires the real Candle prover")
    def test_filled_receipt_is_sourced_from_a_recorded_check_at_that_cut(self):
        capture(self.directory)
        resume(self.directory)
        with sqlite3.connect(self.journal.resolve().as_uri() + "?mode=ro", uri=True) as db:
            events = [json.loads(row[0]) for row in db.execute(
                "SELECT event FROM journal WHERE branch=? ORDER BY sequence", (BUILDER,))]
        checked = next(e["verified_event"] for e in events if e["op"] == "witness-filled")
        frames = read_scene(self.journal)["frames"]
        stale = next(frame for frame in frames if frame["label"] == "Reply out of scope")
        stale_ids = {node["id"] for node in stale["nodes"] if node["status"] == "stale"}
        self.assertEqual(stale_ids, {"11", "12"})
        self.assertFalse(any(node.get("proof") for node in stale["nodes"]))
        self.assertNotIn(checked, json.dumps(frames[0]))
        self.assertIn(checked, json.dumps(frames[-1]))
        for event in ("11", "12", "13"):
            self.assertIn(checked, json.dumps(nodes_by_id(frames[-1])[event]))
        self.assertNotIn(checked, json.dumps(read_scene(self.journal, allowed=set())))
