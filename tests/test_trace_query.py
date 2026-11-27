"""An instrument authored after capture reads a formerly unobservable cut."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.resident_query import Custodian
from runtime.observations import TRACE_ADDRESS, read_slice, trace_index
from test_vat import worker


def capture(events):
    with worker() as source:
        source.call("suspend", code=["first"], slot="lhs")
        source.step(*events)
        candidates = source.call("candidates")
        receipt = source.call("issue", target="arrival")
        source.call("resume", receipt=receipt)
        return source.call("snapshot"), candidates


class TraceQueryTests(unittest.TestCase):
    def test_only_selected_cuts_travel(self):
        straight, _ = capture(["idle", "idle", "idle", "grow"])
        crossed, _ = capture(["idle", "swap", "swap", "grow"])
        with tempfile.TemporaryDirectory() as folder:
            archive_db = Path(folder) / "archive.db"
            guest_db = Path(folder) / "guest.db"
            with Custodian(archive_db, 20) as archive:
                archive.call("publish-image", root=7, image=straight)
                archive.call("publish-image", root=8, image=crossed)
                left = archive.call("trace-slice", root=7, cuts=[4, 1, 0, 1])
                right = archive.call("trace-slice", root=8, cuts=[0, 1, 4])
                self.assertEqual(left.encode("ascii"), right.encode("ascii"))
                self.assertEqual(left, '{"entries":[[0,0,0],[0,1,0],[0,4,2]],"version":1}')
                self.assertEqual(archive.call("trace-slice", root=7, cuts=[]),
                                 '{"entries":[],"version":1}')
                for cuts in [[5], [-1], [True]]:
                    self.assertFalse(archive.send("trace-slice", root=8, cuts=cuts)["ok"])
                wider = [archive.call("trace-slice", root=root, cuts=[0, 1, 2, 4]) for root in [7, 8]]
                self.assertNotEqual(*wider)
                self.assertEqual([read_slice(body)[2] for body in wider], [[0, 2, 0], [0, 2, 1]])

            # The guest opens after the archive has exited and receives only the
            # returned bytes. Its own root identifier is fresh.
            with Custodian(guest_db, 30) as guest:
                guest.call("publish-slice", root=71, slice=left)
                guest.call("publish-slice", root=71, slice=right)
                record = guest.call("root-info", root=71)
                self.assertEqual(record, {"kind": "table", "entries": read_slice(left)})
                question = [10, 1, 0, 30, 71, TRACE_ADDRESS, 4]
                self.assertEqual(guest.call("answer", question=question), [*question, 2])
                self.assertFalse(guest.send("answer", question=[10, 1, 1, 30, 71, TRACE_ADDRESS, 2])["ok"])
                smuggled = json.dumps({**json.loads(left), "image": crossed})
                self.assertFalse(guest.send("publish-slice", root=72, slice=smuggled)["ok"])
                self.assertIsNone(guest.call("root-info", root=72))

    def test_index_admits_only_grounded_trace(self):
        with worker() as source:
            source.call("suspend", code=["tip"], slot="rhs")
            with self.assertRaisesRegex(ValueError, "settled"):
                trace_index(source.call("snapshot"))
            source.call("resume", receipt=source.call("issue", target="old-rhs"))
            self.assertEqual(trace_index(source.call("snapshot")), [[TRACE_ADDRESS, 0, 1]])

        snapshot, _ = capture(["idle", "swap", "swap", "grow"])
        self.assertEqual([entry[2] for entry in trace_index(snapshot)], [0, 0, 1, 0, 2])
        bad_result = json.loads(snapshot)
        bad_result["settled"]["result"] = "old-rhs"
        with self.assertRaises(ValueError):
            trace_index(json.dumps(bad_result))
        bad_walk = json.loads(snapshot)
        bad_walk["settled"]["receipt"][-2] = 0
        with self.assertRaises(ValueError):
            trace_index(json.dumps(bad_walk))

    def test_resident_differentiates_same_home_first_tip(self):
        straight, candidates = capture(["idle", "idle", "idle", "grow"])
        crossed, same_candidates = capture(["idle", "swap", "swap", "grow"])
        self.assertEqual(candidates, same_candidates)

        # Neither old vat is online when the following resident is authored.
        # Old home, first, tip are all equal. The old program's actual return
        # also agrees. The new program asks for the second intermediate cut.
        for snapshot in (straight, crossed):
            facts = trace_index(snapshot)
            self.assertEqual([facts[i][2] for i in (0, 1, 4)], [0, 0, 2])
            self.assertEqual(json.loads(snapshot)["settled"]["result"], "old-lhs")

        reader_world, archive_world = 10, 20
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            with Custodian(directory / "archive.db", archive_world) as archive:
                archive.call("publish-image", root=7, image=straight)
                archive.call("publish-image", root=8, image=crossed)
                archive.call("publish-image", root=7, image=straight)
                self.assertFalse(archive.send("publish-image", root=7, image=crossed)["ok"])
                same_readings = json.loads(straight)
                same_readings["code"] = ["home"]
                self.assertEqual(trace_index(json.dumps(same_readings)), trace_index(straight))
                self.assertFalse(archive.send("publish-image", root=7, image=json.dumps(same_readings))["ok"])
                bad_result = json.loads(crossed)
                bad_result["settled"]["result"] = "arrival"
                self.assertFalse(archive.send("publish-image", root=9, image=json.dumps(bad_result))["ok"])
                self.assertIsNone(archive.call("root-info", root=9))

            with Custodian(directory / "archive.db", archive_world) as archive, \
                    Custodian(directory / "reader.db", reader_world) as reader:
                for root, image in [(7, straight), (8, crossed)]:
                    record = archive.call("root-info", root=root)
                    self.assertEqual((record["kind"], record["image"]), ("image", image))
                program = [
                    {"ask": {"world": archive_world, "root": {"param": "image"},
                             "method": TRACE_ADDRESS, "arg": 2}},
                    {"put": {"key": 17, "version": 0, "value": {"eq": [{"field": [0, "answer"]}, 1]},
                             "cite": [0]}},
                ]
                reader.call("start", branch=1, program=program)
                for child, root, expected in [(2, 7, 0), (3, 8, 1)]:
                    reader.call("fork", branch=1, child=child)
                    reader.call("fill", branch=child, bindings={"image": root})
                    question = reader.call("tick", branch=child)["question"]
                    self.assertEqual(question[3:], [archive_world, root, TRACE_ADDRESS, 2])
                    statement = archive.call("answer", question=question)
                    self.assertEqual(statement, [*question, expected])
                    reader.call("deliver", branch=child, statement=statement)
                    reader.call("tick", branch=child)
                    edit = reader.call("inspect", branch=child)["objects"][0]
                    self.assertEqual((edit["value"], edit["citations"]), (expected, [statement]))
                self.assertEqual(reader.call("tick", branch=1)["params"], ["image"])


if __name__ == "__main__":
    unittest.main()
