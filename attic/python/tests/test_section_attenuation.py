import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_handoff import OPEN, source
from runtime import section_attenuation as attenuation, section_view, section_view_native
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


class NativeAttenuation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = section_view_native.open_worker()
        cls.addClassCleanup(cls.worker.close)

    def test_exact_acquisition_released_handles_and_zero_values(self):
        rows = [[50, 2, None, []], [42, 3, 0, [[8, 6]]], [71, 1, None, []]]
        rules = [{"name": 5, "from": 42, "reading": True, "origin": {"expect": 0, "as": 100},
                  "path": [{"index": 7, "from": 8, "expect": 6, "as": 0},
                           {"index": 9, "from": 8, "expect": 99, "as": 321}]}]
        reads = [[2, 42, 0], [3, 42, 0], [4, 42, 8], [4, 42, 8]]
        child = [[5, 3, 100, [[7, 0]]]]
        self.assertEqual(attenuation.run(self.worker, rows, [0, 1, 2, 3, 4], rules),
                         (child, [[1, 42, 0], *reads]))
        self.assertEqual(attenuation.run(self.worker, rows, [0, 2, 3, 4], rules),
                         (child, [[0, 0, 0], [0, 1, 0], *reads]))
        self.assertEqual(section_view_native.read(self.worker, section_view_native.table(child),
                                                "step", (5, 7)), (True, 0))

    def test_missing_name_and_unheld_field_have_different_authorized_footprints(self):
        rows = [[42, 3, 0, []]]
        slot = [{"name": 8, "from": 99}]
        self.assertEqual(attenuation.run(self.worker, rows, [0], slot),
                         (None, [[0, 0, 0], [0, 1, 0]]))
        private = [dict(slot[0], origin={"expect": 0, "as": 20})]
        self.assertEqual(attenuation.run(self.worker, rows, [0], private), (None, []))
        self.assertEqual(attenuation.run(self.worker, rows, [], []), ([], []))

    def test_hidden_provenance_cannot_change_child_or_trace(self):
        rules = [{"name": 0, "from": 42, "reading": True}]
        answers = [attenuation.run(self.worker, rows, [1, 2], rules) for rows in (
            [[42, 3, 9, [[0, 100]]], [9, 4, 6, []]],
            [[8, 1, 73, []], [42, 3, None, []]],
        )]
        self.assertEqual(answers, [([[0, 3, None, []]], [[1, 42, 0], [2, 42, 0]])] * 2)

    def test_publishing_a_method_or_transfer_right_requires_parent_grant(self):
        self.assertEqual(section_view.rights({"methods": ["reading"]}, [0, 2], False), ([2], False))
        for req in ({"methods": ["origin"]}, {"portable": True}, {"methods": [True]}):
            with self.subTest(req=req), self.assertRaises(Refused):
                section_view.rights(req, [0, 2], False)


class ReissueCustody(unittest.TestCase):
    def setUp(self):
        self.store = Store(":memory:", 10, NativeKernel(native_worker()))
        self.addCleanup(self.store.close)
        self.owners = []
        for branch, root in ((1, 50), (2, 51)):
            boot = self.store.turn({"op": "start-scoped", "branch": branch, "source": source(),
                                    "live_policy": OPEN, "replay_policy": OPEN})
            owner = {"branch": branch, "ticket": boot["ticket"]}
            self.owners.append(owner)
            section_view.save(self.store, root, {"owner": owner}, [[8, 3, None, []]])
        self.rules = [{"name": 10, "from": 8, "reading": True}]

    def issue(self, reissuable):
        return self.store.turn({"op": "derive-section-view", "root": 52, "parent": 50,
                                "program": self.rules, "reissuable": reissuable})

    def reissue(self):
        return self.store.turn({"op": "derive-section-view", "root": 53, "parent": 51, "previous": 52})

    def test_public_rows_confer_no_private_program_reissue_right(self):
        self.issue(False)
        with self.assertRaisesRegex(Refused, "reissue"):
            self.reissue()
        self.assertIsNone(self.store.one("SELECT content FROM roots WHERE id='53'"))

    def test_complete_current_footprint_skips_execution_and_uses_new_receiver(self):
        self.issue(True)
        with patch.object(attenuation, "run", side_effect=AssertionError("recompiled an unchanged image")):
            result = self.reissue()
        binding = section_view._current(self.store, 10, result["root"])
        self.assertEqual(binding["owner"], self.owners[1])
        self.assertEqual(binding["rows"], [[10, 3, None, []]])
        self.assertEqual(binding["regraft"]["transport"], "reused")

    def test_revoke_old_author_after_readback_refuses_new_root_atomically(self):
        self.issue(True)
        save = section_view.save

        def recut(*args, **kwargs):
            owner = self.owners[0]
            self.store.turn({"op": "set-scoped-authority", "branch": owner["branch"],
                             "ticket": owner["ticket"], "live_policy": OPEN, "replay_policy": OPEN})
            return save(*args, **kwargs)

        with patch.object(section_view, "save", side_effect=recut), self.assertRaisesRegex(Refused, "changed cut"):
            self.reissue()
        self.assertIsNone(self.store.one("SELECT content FROM roots WHERE id='53'"))
        self.assertIsNone(self.store.one("SELECT binding FROM section_views WHERE root='53'"))
