"""Check the source encoding of a nested, partially defined coordinate view."""
import unittest

from calculus.check import packet
from calculus.coordinates import coordinate_verdict, readout_words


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


class CoordinateObserver(unittest.TestCase):
    def test_observer_wraps_the_original_return_packet(self):
        opening = dict(frame=[1, 70, 0], observations={"9": 13}, facts=[[2, 5, 7]])
        view = {"on-view": {"names": [8], "readouts": [{"name": 8, "program": {"field": [0, 9]}}],
                           "program": {"field": [0, 1]}}}
        self.assertEqual(packet(dict(op="observe-coordinate", observer=view, **opening)),
                         [35, 3, 2, 0, 9, *packet(dict(op="return-coordinate", **opening))[1:]])

    def test_partial_consensus_and_conflict(self):
        def decode(words):
            return coordinate_verdict({"op": "observe-coordinate"}, words)

        self.assertEqual(decode([14, 0]), dict(accepted=True, status="common", value=None))
        self.assertEqual(decode([14, 1, 0]), dict(accepted=True, status="common", value=0))
        self.assertEqual(decode([15, 4, 0, 7, 1, 0]), dict(
            accepted=False, status="conflict", witnesses=[dict(candidate=4, value=None), dict(candidate=7, value=0)]))
        self.assertEqual(decode([12])["status"], "empty-fiber")
        self.assertEqual(decode([6, 1, 30, 5, 0])["missing_facts"], [[30, 5, 0]])
        for words in ([14, 1], [14, 0, 9], [14, 2], [14, 1, -1], [15, 4, 0, 7, 1],
                      [15, 4, 0, 7, 0], [15, 4, 0, 4, 1, 0], [15, 4, 0, 7, 1, 1, 9], [6, 0]):
            with self.subTest(words=words), self.assertRaises(RuntimeError):
                decode(words)
