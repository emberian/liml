"""Route a pre-issue cursor through an intermediate vat and back to its author."""

import sys
import unittest
from pathlib import Path
from unittest.mock import Mock, call

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from runtime.capsule_store import digest
from runtime.mesh import Mesh


def addressed(body):
    return {**body, "root": int(digest(body), 16)}


def envelope(body):
    return {**body, "digest": digest(body)}


class GenerativeCursorMesh(unittest.TestCase):
    def setUp(self):
        self.mesh = Mesh({1: {}, 2: {}, 3: {}})
        self.addCleanup(self.mesh.close)
        self.mesh._send = Mock()
        self.owner = {"world": 3, "branch": 5, "revision": 0}
        self.steps = [{"occurrence": [], "intermediate": [7]}]
        source = load(ROOT / "calculus/examples/generative-capture.json")
        profile = {"decoder_sha256": "1" * 64, "agda_command_sha256": "2" * 64, "library": "cubical-0.9"}
        self.saved = addressed({"kind": "generative-key-checkpoint/1", "world": 1, "source": source,
                                "steps": self.steps, "manifest": profile})
        self.origin = {"world": 1, "root": self.saved["root"]}
        self.body = {"world": 2, "root": 1, "origin": self.origin, "checkpoint": self.saved}
        self.meta = {"world": 3, "root": 1, "origin": self.origin, "checkpoint_digest": digest(self.saved)}
        self.q = {**self.meta, "branch": 30, "owner_digest": digest(self.owner),
                  "extension": [True], "regraft": None, "further": []}
        self.publication = addressed({"kind": "generative-source-publication/1", "world": 1, "image": [3, 4]})
        self.request = {"op": "request-generative-resume", "root": 1, "branch": 30, "owner": self.owner,
                        "extension": [True]}
        self.parent = {**self.meta, "kind": "generative-cursor-resume/1", "question_digest": digest(self.q)}

    def resume(self):
        return self.mesh.generative_route({"op": "resume-generative-cursor", "world": 3, "root": 1,
                                           "branch": 30, "owner": self.owner, "extension": [True]})

    def carry(self):
        return self.mesh.generative_route({"op": "carry-generative-cursor", "world": 2, "root": 1,
                                           "target": 3, "as_root": 1})

    def test_intermediate_forwards_original_cursor_and_receiver_asks_original_author(self):
        sealed = envelope(self.body)
        issued = {"parent": self.parent}
        self.mesh._send.side_effect = [sealed, self.meta, self.q,
                                       {"question": self.q, "publication": self.publication}, issued]
        self.assertEqual(self.carry(), self.meta)
        self.assertEqual(self.resume(), issued)
        self.assertEqual(self.mesh._send.call_args_list, [
            call(2, {"op": "export-generative-cursor", "root": 1}),
            call(3, {"op": "install-generative-cursor", "root": 1, "envelope": sealed}),
            call(3, self.request),
            call(1, {"op": "derive-generative-resume", "question": self.q}),
            call(3, {"op": "issue-generative-resume", "owner": self.owner,
                     "question": self.q, "publication": self.publication}),
        ])

    def test_export_must_bind_both_source_addresses_before_install(self):
        wrong_original = {**self.origin, "root": self.origin["root"] + 1}
        for sealed in (envelope(dict(self.body, world=1)), envelope(dict(self.body, root=True)),
                       envelope(dict(self.body, origin=wrong_original)),
                       envelope(dict(self.body, origin=dict(self.origin, world=True))),
                       dict(envelope(self.body), digest="0" * 64)):
            with self.subTest(sealed=sealed):
                self.mesh._send.reset_mock()
                self.mesh._send.return_value = sealed
                with self.assertRaises(ValueError):
                    self.carry()
                self.mesh._send.assert_called_once_with(2, {"op": "export-generative-cursor", "root": 1})

    def test_install_acknowledges_the_local_address_and_original_checkpoint(self):
        for changed in ({"root": True}, {"world": 2}, {"origin": {**self.origin, "world": True}},
                        {"checkpoint_digest": "0" * 64}):
            with self.subTest(changed=changed):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [envelope(self.body), {**self.meta, **changed}]
                with self.assertRaises(ValueError):
                    self.carry()
                self.assertEqual(self.mesh._send.call_count, 2)

    def test_receiver_question_binds_the_requested_derivative_before_contacting_author(self):
        for changed in ({"world": 2}, {"root": True}, {"branch": 31}, {"owner_digest": "0" * 64},
                        {"extension": [1]}, {"regraft": {}}, {"further": self.steps},
                        {"origin": {**self.origin, "world": True}}):
            with self.subTest(changed=changed):
                self.mesh._send.reset_mock()
                self.mesh._send.return_value = {**self.q, **changed}
                with self.assertRaises(ValueError):
                    self.resume()
                self.mesh._send.assert_called_once_with(3, self.request)

    def test_explicit_regraft_and_further_contraction_follow_the_same_author_round_trip(self):
        regraft = load(ROOT / "calculus/examples/generative-grown-cut.json")
        further = [{"occurrence": [0], "intermediate": [6, 1]}]
        change = {"regraft": regraft, "further": further}
        question = {**self.q, **change}
        issued = {"parent": {**self.parent, "question_digest": digest(question)}}
        self.mesh._send.side_effect = [question, {"question": question, "publication": self.publication}, issued]
        self.assertEqual(self.mesh.resume_generative_cursor(3, 1, 30, self.owner, [True], **change), issued)
        self.assertEqual(self.mesh._send.call_args_list, [
            call(3, {**self.request, **change}),
            call(1, {"op": "derive-generative-resume", "question": question}),
            call(3, {"op": "issue-generative-resume", "owner": self.owner,
                     "question": question, "publication": self.publication}),
        ])

    def test_authors_reply_must_match_the_entire_question_and_its_custodian(self):
        for q, item in ((dict(self.q, extension=[1]), self.publication),
                        (dict(self.q, further=self.steps), self.publication),
                        (dict(self.q, root=True), self.publication),
                        (self.q, addressed({"kind": "generative-source-publication/1", "world": 2, "image": [3, 4]})),
                        (self.q, dict(self.publication, world=True))):
            with self.subTest(question=q, publication=item):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [self.q, {"question": q, "publication": item}]
                with self.assertRaises(ValueError):
                    self.resume()
                self.assertEqual(self.mesh._send.call_args_list,
                                 [call(3, self.request), call(1, {"op": "derive-generative-resume", "question": self.q})])

    def test_issued_parent_binds_the_question_and_both_root_addresses(self):
        for changed in ({"question_digest": "0" * 64}, {"root": True}, {"origin": dict(self.origin, world=True)}):
            with self.subTest(changed=changed):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [self.q, {"question": self.q, "publication": self.publication},
                                               {"parent": {**self.parent, **changed}}]
                with self.assertRaises(ValueError):
                    self.resume()
                self.assertEqual(self.mesh._send.call_count, 3)

    def test_private_member_turns_require_a_mesh_route(self):
        for op in ("export-generative-cursor", "install-generative-cursor", "request-generative-resume",
                   "derive-generative-resume", "issue-generative-resume"):
            with self.subTest(op=op), self.assertRaises(ValueError):
                self.mesh.invoke(3, {"op": op})
        self.mesh._send.assert_not_called()

    def test_boolean_root_is_rejected_before_contacting_any_member(self):
        with self.assertRaises(ValueError):
            self.mesh.carry_generative_cursor(2, True, 3, 1)
        with self.assertRaises(ValueError):
            self.mesh.carry_generative_cursor(2, 1, 3, True)
        with self.assertRaises(ValueError):
            self.mesh.resume_generative_cursor(3, True, 30, self.owner, [])
        self.mesh._send.assert_not_called()


if __name__ == "__main__":
    unittest.main()
