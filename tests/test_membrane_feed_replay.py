"""Recover revision feeds from the original durable telescope and pre-index journal."""

from contextlib import closing
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import membrane_vats as vats
from runtime import json_words, membrane_feed_replay
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


def feed(mesh, world, branch):
    return mesh.invoke(world, {"op": "membrane-events", "branch": branch, "after": 0, "limit": 100})


class MembraneFeedReplay(unittest.TestCase):
    def test_rebuilds_a_source_and_a_carried_generation_without_changing_their_histories(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            vats.capture(directory)
            owners = vats.members(directory, (vats.SCREEN, vats.LAB))
            branches = ((vats.SCREEN, vats.BRANCH), (vats.LAB, vats.COPY))
            with closing(Store(directory / f"{vats.LAB}.sqlite", vats.LAB, NativeKernel())) as store:
                with store.transaction():
                    branch = str(vats.COPY)
                    membrane_feed_replay.rebuild(store, branch, store.state(branch))
            with Mesh(owners) as mesh:
                self.assertEqual(feed(mesh, vats.LAB, vats.COPY)["head"], 0)
                # The receiving branch starts at revision zero with its lens already at generation four.
                vats.publish(mesh, vats.LENS, 4, 290, [[vats.LENS_METHOD, 41, 115]])
                first = mesh.poll_membrane(vats.LAB, vats.COPY, 2)
                self.assertEqual((first["revision"], first["value"]), (1, 115))
                mesh.invoke(vats.LAB, {"op": "edit-membrane", "branch": vats.COPY,
                            "index": 2, "revision": 1, "binding": {"freeze": True}})
                expected = {w: feed(mesh, w, b) for w, b in branches}
                states = {w: mesh.invoke(w, {"op": "inspect", "branch": b}) for w, b in branches}
            self.assertTrue(any(e["kind"] == "withdraw" for e in expected[vats.SCREEN]["events"]))
            self.assertTrue(any(len(e["changes"]) > 1 for e in expected[vats.SCREEN]["events"]))
            self.assertEqual(expected[vats.LAB]["events"][-1]["changes"], [])

            # Simulate an old journal that acquired a new, indexed turn before anyone
            # paged its past. A disagreement with that later turn must roll back the fill.
            for w, b in branches:
                with closing(sqlite3.connect(directory / f"{w}.sqlite")) as db, db:
                    db.execute("DELETE FROM membrane_events WHERE branch=? AND revision<?",
                               (str(b), expected[w]["head"]))
                    if w == vats.SCREEN:
                        # Older snapshots need not have the derived per-slot blocker cache.
                        (snapshot,) = db.execute("SELECT state FROM branches WHERE id=?", (str(b),)).fetchone()
                        old = json_words.loads(snapshot)
                        del old["view"]["blockers"]
                        db.execute("UPDATE branches SET state=? WHERE id=?",
                                   (json_words.dumps(old, sort_keys=True), str(b)))
                        del states[w]["view"]["blockers"]
                        (tail,) = db.execute("SELECT event FROM membrane_events WHERE branch=?", (str(b),)).fetchone()
                        damaged = dict(json_words.loads(tail), status="different")
                        db.execute("UPDATE membrane_events SET event=? WHERE branch=?",
                                   (json_words.dumps(damaged, sort_keys=True), str(b)))
            with Mesh(owners) as mesh:
                with self.assertRaisesRegex(ValueError, "disagrees with its recorded transition"):
                    feed(mesh, vats.SCREEN, vats.BRANCH)
            with closing(sqlite3.connect(directory / f"{vats.SCREEN}.sqlite")) as db, db:
                (remaining,) = db.execute("SELECT count(*) FROM membrane_events WHERE branch=?",
                                          (str(vats.BRANCH),)).fetchone()
                self.assertEqual(remaining, 1)
                db.execute("UPDATE membrane_events SET event=? WHERE branch=?", (tail, str(vats.BRANCH)))

            with Mesh(owners) as mesh:
                for w, b in branches:
                    self.assertEqual(feed(mesh, w, b), expected[w])
                    self.assertEqual(mesh.invoke(w, {"op": "inspect", "branch": b}), states[w])


if __name__ == "__main__":
    unittest.main()
