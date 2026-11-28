"""A pre-issue checkpoint survives two physical transfers and a vat restart."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from cake.replay import native_worker
from examples.scoped_family import policy
from runtime import generative_publication as publication
from runtime.capsule_store import digest
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.resident import Store


# Agda reductions of generative-source.json at [] then [0]. The producer
# replays these fixed answers. No receiver-side validation or native call is stubbed.
PREFIX = {"occurrence": [], "intermediate": [11, 1, 9, 3, 0, 1, 8, 7, 4, 5, 14, 14, 10, 5, 14, 17, 15]}
NEXT = {"occurrence": [0], "intermediate": [11, 1, 10, 5, 14, 17, 15]}
IMAGE = [3, 1, 4, 0, 0, 2, 1, 0, 4, 0, 0, 10, 0, 0, 20, 1, 1, 4, 1, 1, 6]
FACTS = policy([0, 10, 4], [0, 20, 6], [1, 10, 5])


def rehash(record, field):
    body = {k: v for k, v in record.items() if k != field}
    value = digest(body)
    return {**body, field: int(value, 16) if field == "root" else value}


class GenerativeCursorStore(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.vats = {}
        self.addCleanup(self.close_vats)
        self.reopen()
        self.source = json.loads((ROOT / "calculus/examples/generative-source.json").read_text())
        self.document = {"source": self.source, "occurrence": []}
        self.owner = self.start_owner(3)
        # Retain the real decoder-release hash and full manifest validation.
        # This executable stands in for the fixed producer's command identity.
        p = patch.object(publication, "_agda", return_value=Path(sys.executable))
        p.start()
        self.addCleanup(p.stop)
        p = patch.object(publication.generative_source, "advance_frame", side_effect=self.advance)
        p.start()
        self.addCleanup(p.stop)
        p = patch.object(publication, "_lower", side_effect=self.lower)
        p.start()
        self.addCleanup(p.stop)

    def advance(self, source, prefix, site, *, agda):
        self.assertEqual(source, self.source)
        self.assertEqual((prefix, site), ([], []))
        return PREFIX["intermediate"]

    def lower(self, source, steps, extension, regraft, agda):
        self.assertEqual((source, steps, extension, regraft), (self.source, [PREFIX, NEXT], [False], None))
        return IMAGE

    def close_vats(self):
        for vat in self.vats.values():
            vat.close()
        self.vats.clear()

    def reopen(self):
        self.close_vats()
        for w in (1, 2, 3):
            self.vats[w] = Store(self.directory / f"{w}.sqlite", w, NativeKernel(native_worker()))

    def start_owner(self, world):
        program = OperationProgram.compile({"key": "Nat"}, {}, "Nat", {"return": {"param": "key"}})
        source = {"setup": [], "client": {"at": [world, 90], "program": program.source(),
                                          "values": {"key": 10}, "links": {}}}
        return self.vats[world].turn({"op": "start-scoped", "branch": 90, "source": source,
                                      "live_policy": FACTS, "replay_policy": FACTS})["ticket"]

    def send(self, w, op, **payload):
        return self.vats[w].turn({"op": op, **payload})

    def carry(self):
        cursor = self.send(1, "park-generative-cursor", document=self.document)
        self.assertEqual(cursor["steps"], [PREFIX])
        root = cursor["root"]
        origin = {"world": 1, "root": root}
        for sender, local, receiver, alias in ((1, root, 2, 601), (2, 601, 3, 701)):
            envelope = self.send(sender, "export-generative-cursor", root=local)
            expected = {"world": sender, "root": local, "origin": origin, "checkpoint": cursor}
            self.assertEqual(envelope, {**expected, "digest": digest(expected)})
            for _ in range(2):
                meta = self.send(receiver, "install-generative-cursor", root=alias, envelope=envelope)
                self.assertEqual(meta, {"world": receiver, "root": alias, "origin": origin,
                                        "checkpoint_digest": digest(cursor)})
        return cursor

    def question(self, **overrides):
        request = {"root": 701, "branch": 8, "owner": self.owner,
                   "further": [NEXT], "extension": [False]}
        return self.send(3, "request-generative-resume", **{**request, **overrides})

    def issue(self, answer, owner=None):
        return self.send(3, "issue-generative-resume", owner=self.owner if owner is None else owner, **answer)

    def test_reopen_then_issue_once_at_the_receiving_cut(self):
        cursor = self.carry()
        q = self.question()
        self.reopen()
        self.assertEqual(self.question(), q)
        recalled = self.send(3, "export-generative-cursor", root=701)
        self.assertEqual(recalled["checkpoint"], cursor)
        for world in (2, 3):
            with self.subTest(world=world), self.assertRaisesRegex(ValueError, "original producing vat"):
                self.send(world, "derive-generative-resume", question=q)
        response = self.send(1, "derive-generative-resume", question=q)
        self.assertEqual(response["question"], q)
        self.assertEqual(response["publication"]["steps"], [PREFIX, NEXT])
        self.assertEqual(response["publication"]["manifest"]["source"], cursor["manifest"])
        result = self.issue(response)
        parent = {"kind": "generative-cursor-resume/1", "world": 3, "root": 701,
                  "origin": {"world": 1, "root": cursor["root"]},
                  "checkpoint_digest": digest(cursor), "question_digest": digest(q)}
        self.assertEqual((result["status"], result["duplicate"], result["parent"]), ("offered", False, parent))
        self.assertEqual(result["offer"], [1, *IMAGE, 1, 5, 10, 5])
        self.reopen()
        self.assertEqual(self.issue(response), {**result, "duplicate": True})
        self.assertEqual(self.vats[3].db.execute("SELECT count(*) FROM journal WHERE branch='8'").fetchone(), (1,))

    def test_alias_is_immutable_and_source_custody_is_checked_on_return(self):
        cursor = self.carry()
        envelope = self.send(2, "export-generative-cursor", root=601)
        # A remote issuer may own other authentic checkpoints. This new root
        # is well-formed and independently sealed, but cannot replace alias 701.
        altered = rehash({**cursor, "steps": [NEXT]}, "root")
        different = rehash({**envelope, "origin": {"world": 1, "root": altered["root"]},
                            "checkpoint": altered}, "digest")
        with self.assertRaisesRegex(ValueError, "immutable root"):
            self.send(3, "install-generative-cursor", root=701, envelope=different)
        # Returning to the alleged author requires the actual author record.
        with self.assertRaisesRegex(ValueError, "producing vat"):
            self.send(1, "install-generative-cursor", root=71, envelope=different)
        with self.assertRaisesRegex(ValueError, "exported bytes"):
            self.send(3, "install-generative-cursor", root=702, envelope={**envelope, "root": 602})
        with self.assertRaisesRegex(ValueError, "different author"):
            self.send(3, "install-generative-cursor", root=702,
                      envelope=rehash({**envelope, "origin": {"world": 2, "root": 601}}, "digest"))
        self.assertEqual(self.send(3, "export-generative-cursor", root=701)["checkpoint"], cursor)
        with self.assertRaises(ValueError):
            self.send(3, "export-generative-cursor", root=702)

    def test_readdressed_publication_must_extend_exact_source_profile_and_key_trace(self):
        self.carry()
        q = self.question()
        answer = self.send(1, "derive-generative-resume", question=q)
        item = answer["publication"]
        for field, value in (
            ("world", 2),
            ("source", {**self.source, "values": [20, 10, 4, 6]}),
            ("manifest", {**item["manifest"], "source": {**item["manifest"]["source"], "agda_command_sha256": "0" * 64}}),
            ("steps", [{**PREFIX, "intermediate": NEXT["intermediate"]}, NEXT]),
            ("steps", [PREFIX, {**NEXT, "occurrence": [1]}]),
            ("steps", [PREFIX, {**NEXT, "intermediate": PREFIX["intermediate"]}]),
            ("steps", [PREFIX]),
            ("extension", [True]),
            ("regraft", {"spine": [], "declarations": [], "arguments": [], "values": []}),
        ):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                self.issue({"question": q, "publication": rehash({**item, field: value}, "root")})
        self.assertIsNone(self.vats[3].one("SELECT state FROM branches WHERE id=?", "8"))
        self.assertFalse(self.issue(answer)["duplicate"])

    def test_branch_registration_and_receiving_owner_are_checked_on_replay(self):
        self.carry()
        q = self.question()
        answer = self.send(1, "derive-generative-resume", question=q)
        other_owner = self.start_owner(2)
        with self.assertRaises(ValueError):
            self.issue(answer, other_owner)
        with self.assertRaises(ValueError):
            self.issue({**answer, "question": {**q, "world": 2}})
        with self.assertRaises(ValueError):
            self.issue({**answer, "question": {**q, "owner_digest": digest(other_owner)}})
        with self.assertRaises(ValueError):
            self.issue({**answer, "question": self.question(branch=90)})
        self.issue(answer)
        # Both questions justify the same source bytes. Reusing the existing
        # branch still requires the exact registration, including its question.
        alternative = self.question(further=[{"occurrence": [0]}])
        with self.assertRaisesRegex(ValueError, "different generative registration"):
            self.issue({**answer, "question": alternative})
        new_owner = self.vats[3].turn({"op": "set-scoped-authority", "branch": 90, "ticket": self.owner,
                                       "live_policy": policy(), "replay_policy": FACTS})["ticket"]
        self.reopen()
        with self.assertRaisesRegex(ValueError, "owner changed cut"):
            self.issue(answer)
        with self.assertRaisesRegex(ValueError, "current owner"):
            self.issue(answer, new_owner)
        fresh = self.question(branch=9, owner=new_owner)
        with self.assertRaisesRegex(ValueError, "receiving grants"):
            self.issue({**answer, "question": fresh}, new_owner)
        self.assertIsNone(self.vats[3].one("SELECT state FROM branches WHERE id=?", "9"))


if __name__ == "__main__":
    unittest.main()
