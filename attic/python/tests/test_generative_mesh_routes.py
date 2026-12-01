"""Custody checks at the generative mesh boundary, with scripted member replies."""

import sys
import unittest
from pathlib import Path
from unittest.mock import Mock, call

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.capsule_store import digest
from runtime.mesh import Mesh


def sealed_archive(world=1, branch=11, root=20):
    body = {"world": world, "branch": branch, "root": root, "cut": [7]}
    return {**body, "sha256": digest(body)}


class GenerativeMeshRoutes(unittest.TestCase):
    def setUp(self):
        self.mesh = Mesh({1: {}, 2: {}})
        self.addCleanup(self.mesh.close)
        self.mesh._send = Mock()
        self.ticket = {"format": "scoped-ticket/1", "world": 1, "branch": 11, "revision": 0}
        self.fact = [1, 10, 9]
        self.q = {"caller": 1, "branch": 11, "slot": 0, "world": 2, "root": 20,
                  "candidate": 9, "fact": self.fact, "claim": {"scope": [1], "cases": [[9, [9]]]}}
        self.reply = {"question": self.q, "witness": None, "proof": None}

    def test_same_vat_carry_creates_a_distinct_branch_with_the_sealed_parent(self):
        archive = sealed_archive()
        parent = {k: archive[k] for k in ("world", "branch", "root", "sha256")}
        installed = {"parent": parent}
        self.mesh._send.side_effect = [archive, installed]
        result = self.mesh.carry_generative(1, 11, 20, 1, 12, self.ticket)
        self.assertEqual(result, installed)
        self.assertEqual(self.mesh._send.call_args_list, [
            call(1, {"op": "seal-generative", "branch": 11, "root": 20}),
            call(1, {"op": "install-generative", "branch": 12, "archive": archive,
                     "owner": self.ticket}),
        ])

    def test_identical_branch_rejected_before_sealing(self):
        with self.assertRaises(ValueError):
            self.mesh.carry_generative(1, 11, 20, 1, 11, self.ticket)
        self.mesh._send.assert_not_called()

    def test_source_address_and_contents_bound_before_install(self):
        tampered = dict(sealed_archive(), cut=[8])
        for archive in (sealed_archive(root=21), sealed_archive(branch=12),
                        sealed_archive(world=True), tampered):
            with self.subTest(archive=archive):
                self.mesh._send.reset_mock()
                self.mesh._send.return_value = archive
                with self.assertRaises(ValueError):
                    self.mesh.carry_generative(1, 11, 20, 2, 12, self.ticket)
                self.mesh._send.assert_called_once_with(
                    1, {"op": "seal-generative", "branch": 11, "root": 20})

    def test_receiving_pin_must_identify_the_forwarded_archive_and_address(self):
        archive = sealed_archive()
        parent = {k: archive[k] for k in ("world", "branch", "root", "sha256")}
        for forged_pin in (dict(parent, sha256="0" * 64), dict(parent, world=True)):
            with self.subTest(pin=forged_pin):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [archive, {"parent": forged_pin}]
                with self.assertRaises(ValueError):
                    self.mesh.carry_generative(1, 11, 20, 2, 12, self.ticket)
                self.assertEqual(self.mesh._send.call_count, 2)

    def test_split_delivery_recalls_refusal_from_the_addressed_donor(self):
        result = {"status": "unavailable"}
        self.mesh._send.side_effect = [self.q, self.reply, self.reply, result]
        self.assertEqual(self.mesh.route_generative(1, 11, self.ticket, self.fact), result)
        self.assertEqual(self.mesh._send.call_args_list, [
            call(1, {"op": "question-generative", "branch": 11,
                     "ticket": self.ticket, "fact": self.fact}),
            call(2, {"op": "answer-generative", "question": self.q}),
            call(2, {"op": "recall-generative", "question": self.q}),
            call(1, {"op": "deliver-generative", "branch": 11, "reply": self.reply}),
        ])

    def test_issue_binds_owner_and_physical_fact_before_contacting_donor(self):
        for invalid in (dict(self.q, branch=12), dict(self.q, caller=True), dict(self.q, candidate=8),
                        dict(self.q, claim={"scope": [True], "cases": []}), dict(self.q, fact=[0, 10, 9]), dict(self.q, fact=[True, 10, 9])):
            with self.subTest(question=invalid):
                self.mesh._send.reset_mock()
                self.mesh._send.return_value = invalid
                with self.assertRaises(ValueError):
                    self.mesh.send_generative(1, 11, self.ticket, self.fact)
                self.mesh._send.assert_called_once_with(
                    1, {"op": "question-generative", "branch": 11,
                        "ticket": self.ticket, "fact": self.fact})

    def test_answer_and_recall_match_the_entire_typed_question(self):
        # Python equality aliases True with 1 even inside these lists. Both
        # legs must retain the original JSON word type in the addressed claim.
        for altered in (dict(self.q, slot=3), dict(self.q, candidate=8),
                        dict(self.q, claim=dict(self.q["claim"], scope=[True]))):
            mismatched = dict(self.reply, question=altered)
            with self.subTest(leg="answer", question=altered):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [self.q, mismatched]
                with self.assertRaises(ValueError):
                    self.mesh.route_generative(1, 11, self.ticket, self.fact)
                self.assertEqual(self.mesh._send.call_count, 2)
            with self.subTest(leg="recall", question=altered):
                self.mesh._send.reset_mock()
                self.mesh._send.side_effect = [mismatched]
                with self.assertRaises(ValueError):
                    self.mesh.receive_generative(self.q)
                self.mesh._send.assert_called_once_with(2, {"op": "recall-generative", "question": self.q})

    def test_public_route_accepts_a_question_and_never_a_caller_supplied_reply(self):
        for message in ({"op": "receive-generative", "question": self.q, "reply": self.reply},
                        {"op": "receive-generative", "question": self.reply}):
            with self.subTest(message=message), self.assertRaises(ValueError):
                self.mesh.generative_route(message)
        for op in ("deliver-generative", "recall-generative", "answer-generative",
                   "install-generative", "seal-generative"):
            with self.subTest(op=op), self.assertRaises(ValueError):
                self.mesh.invoke(1, {"op": op})
        self.mesh._send.assert_not_called()


if __name__ == "__main__":
    unittest.main()
