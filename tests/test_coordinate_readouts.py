"""Check the source encoding of a nested, partially defined coordinate view."""
import unittest

from calculus.coordinates import readout_words


class NamedViewReadouts(unittest.TestCase):
    def test_nested_view_words(self):
        program = {"on-view": {
            "readouts": [{"name": 7, "program": {"field": [0, 0]}}],
            "names": [7, 9],
            "program": {"on-view": {
                "readouts": [{"name": 11, "program": {"orElse": [{"field": [1, 1]}, {"field": [0, 1]}]}}],
                "names": [11, 99],
                "program": {"then": [
                    {"field": [0, 1]},
                    {"if": [{"field": [0, 0]}, {"const": 201}, {"width": 1}, {"field": [1, 1]}]},
                ]},
            }},
        }}
        # dc_pack_term applied to the two nested dcv_reindex applications.
        self.assertEqual(readout_words(program), [
            0, 2, 0, 0, 6, 0, 2, 0, 0, 6, 0, 2, 0, 0, 6, 1, 201,
            0, 0, 1, 2, 0, 4, 1, 1, 6, 0, 4, 0, 4,
        ])

    def test_order_repeated_and_missing_names(self):
        readouts = [{"name": 7, "program": {"const": 0}}, {"name": 7, "program": "fail"}]
        view = {"readouts": readouts, "names": [9, 7, 7]}
        for program, words in (({"field": [2, 1]}, [1, 0]), ({"field": [0, 1]}, [0]),
                               ({"field": [0, 0]}, [1, 9]), ("rows", [1, 3])):
            with self.subTest(program=program):
                self.assertEqual(readout_words({"on-view": dict(view, program=program)}), words)

    def test_empty_view_then_focus(self):
        view = {"readouts": [], "names": [], "program": {"then": [{"const": 4}, {"width": 0}]}}
        self.assertEqual(readout_words({"on-view": view}), [1, 4, 1, 4, 1, 1, 0, 4])
