from pathlib import Path
import unittest

from calculus.check import check, load
from calculus.methods import compile_family


EXAMPLE = Path(__file__).resolve().parents[1] / "calculus/examples/resident-methods.json"


class CapsuleMethods(unittest.TestCase):
    def test_observed_answer_and_clock_survive_an_abstract_dispatch_tag(self):
        doc = load(EXAMPLE)
        direct = check(dict(doc, prefix=[], facts=[[120, 2, 1]], budget=1))
        self.assertEqual((direct["pc"], direct["value"], direct["prefix"]),
                         (18, 205, [[120, 2, 1]]))

        physical = [[1120, 70, 0], *doc["facts"][1:]]
        chart = {"names": [[120, 1120]], "read": [[120, [[70, 0, 7, 1]]]]}
        completed = check(dict(doc, facts=physical, charts=[chart]))
        self.assertEqual((completed["pc"], completed["grant"], completed["value"]), (12, 9, 118))
        self.assertEqual(completed["prefix"], doc["facts"])
        self.assertEqual(completed["raw_prefix"], physical)

    def test_menu_uses_one_host_entry_through_different_widths_and_missing_layers(self):
        doc = load(EXAMPLE)
        two_layers = doc["program"]
        one_layer = two_layers["host"]
        host = one_layer["host"]
        widened = dict(two_layers, width=4)
        tables, stride = compile_family([two_layers, widened, one_layer, host])
        self.assertEqual(stride, 12)
        self.assertEqual([len(p) for p in tables], [48] * 4)
        self.assertEqual([p[stride]["ask"]["key"] for p in tables], [120, 120, 20, 10])
        result = check(dict(doc, revised=widened))
        self.assertEqual((result["pc"], result["value"]), (2 * stride, 118))
        with self.assertRaisesRegex(ValueError, "outside the method body"):
            compile_family([dict(one_layer, methods=[{"name": 10, "body": [
                {"probe": {"key": 20, "cases": [], "default": {"local": 1}}}
            ]}])])
