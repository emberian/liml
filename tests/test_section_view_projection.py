import unittest

from runtime.section_view import project
from runtime.section_view_native import table
from runtime.vat import Refused


ONE, TWO = "a" * 64, "b" * 64


class SectionViewProjection(unittest.TestCase):
    def setUp(self):
        self.section = {
            "labels": [0, 0, 2],
            "classes": [{"representative": 0, "selected": True, "status": 4,
                         "rows": [[0, False, ONE], [1, True, TWO]]},
                        {"representative": 2, "selected": False, "status": 0, "rows": []}],
            "proofs": {ONE: {"route": [123]}, TWO: {"route": [456, 789]}},
        }

    def test_path_can_be_granted_independently_of_truth_and_origin(self):
        rows = project(self.section, [{"name": 0, "point": 1, "reading": False, "path": [
            {"index": 33, "token": TWO, "offset": 1, "as": 0},
            {"index": 48, "token": ONE, "offset": 1, "as": 99}]}])
        self.assertEqual(rows, [[0, 0, None, [[33, 0]]]])
        self.assertEqual(table(rows), [1, 1, 0, 0, 0, 0, 1, 33, 0])

    def test_withheld_class_and_absent_selector_release_no_origin(self):
        foreign = "c" * 64
        rows = project(self.section, [
            {"name": 50, "point": 2, "reading": True, "origin": {"token": ONE, "as": 500}},
            {"name": 51, "point": 0, "reading": False, "origin": {"token": foreign, "as": 500}},
            {"name": 52, "point": 1, "reading": True, "origin": {"token": TWO, "as": 0}},
        ])
        self.assertEqual(rows, [[50, 0, None, []], [51, 0, None, []], [52, 4, 0, []]])

    def test_unresolvable_clauses_cannot_hide_invalid_duplicate_names(self):
        muted = {"name": 1, "point": 2, "reading": False}
        with self.assertRaises(Refused):
            project(self.section, [muted, muted])
        hop = {"index": 0, "token": TWO, "offset": 0, "as": 0}
        with self.assertRaises(Refused):
            project(self.section, [dict(muted, path=[hop, hop])])
