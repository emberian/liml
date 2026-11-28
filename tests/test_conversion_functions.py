"""Higher-order closure transport, pool hygiene, and decorated native invocation traces."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from calculus.conversion_functions import (apply_package, form_package, link_checkpoint, mark_trace,
                                           package_type, package_words, read_package)
from calculus.script import execute, initial_checkpoint
from examples.historical_conversion import IDLE_OFFER, RETURN, SOURCE, SWAP_OFFER, WARRANT


ARROW = {"arrow": ["Script", "Script"]}
CHOOSER = {"lam": ["Script", {"lam": ["Script", {"if": [{"addr": "now"}, 4, 2, {"var": 1}, {"var": 0}]}]}]}
SAVED = {"do": [{"addr": {"cap": 0}}, {"return": 21}]}
ARG = {"do": [{"addr": {"cap": 0}}, {"return": 30}]}
IDLE_RETURN = [1, 7, 0, 0, 2, 12, 12, 30, 30, 30]


class ConversionFunctionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = load(SOURCE)
        cls.facts = source["facts"]
        image = initial_checkpoint(source["program"], source["request"])
        cls.idle = execute(image, cls.facts, 2)["checkpoint"]["history"]
        cls.swap = execute(image, cls.facts, 3)["checkpoint"]["history"]

    def test_serialized_residual_function_and_two_separate_cap_zeroes(self):
        closure = read_package(package_words(form_package({"app": [CHOOSER, SAVED]}, [self.swap[0]])))
        self.assertEqual(package_type(closure), ARROW)
        self.assertEqual(closure["value"][0], 2)
        self.assertEqual(closure["value"][3], [[0, [1, [1, 0], [3, 21], [0]]]])
        argument = form_package(ARG, [self.idle[0]])
        script = apply_package(closure, argument)
        self.assertEqual(script["pool"], [self.swap[0], self.idle[0]])
        for live, expected, slot, phase in ((self.idle, RETURN, 0, {"past": 2}),
                                            (self.swap, IDLE_RETURN, 1, {"past": 4})):
            with self.subTest(expected=expected):
                image = link_checkpoint(script, live)
                result = mark_trace(execute(image, self.facts, 1), len(live), 2)
                self.assertEqual(result["words"], expected)
                self.assertEqual(result["trace"][0]["phase"], phase)
                self.assertEqual(result["trace"][0]["source_phase"], {"cap": slot})

        image = link_checkpoint(script, self.idle)
        denied = mark_trace(execute(image, [f for f in self.facts if f != WARRANT], 1), len(self.idle), 2)
        self.assertEqual((denied["status"], denied["detail"], denied["blocked_source_phase"]),
                         ("refused", [6, 1, *WARRANT], {"cap": 0}))
        self.assertEqual(execute(denied["checkpoint"], self.facts, 1)["words"], RETURN)

    def test_function_passed_as_an_argument_to_a_separate_closure(self):
        # This reverses the pool order. The function's lexical environment
        # moves along with its body when the higher-order caller takes it.
        caller = form_package({"lam": [ARROW, {"app": [{"var": 0}, ARG]}]}, [self.idle[0]])
        callee = form_package({"app": [CHOOSER, SAVED]}, [self.swap[0]])
        result = apply_package(caller, read_package(package_words(callee)))
        self.assertEqual(result["pool"], [self.idle[0], self.swap[0]])
        for live, expected, slot in ((self.idle, RETURN, 1), (self.swap, IDLE_RETURN, 0)):
            image = link_checkpoint(result, live)
            r = mark_trace(execute(image, self.facts, 1), len(live), 2)
            self.assertEqual((r["words"], r["trace"][0]["source_phase"]), (expected, {"cap": slot}))

    def test_address_result_and_compound_literal(self):
        use = form_package({"lam": ["Addr", {"seq": [
            {"script": {"if": ["now", 4, 666, {"do": ["now", {"capture": 1}]}, "id"]}},
            {"do": [{"var": 0}, {"return": 21}]}]}]}, [])
        address = form_package({"app": [{"lam": ["Addr", {"var": 0}]}, {"addr": {"cap": 0}}]}, [self.swap[0]])
        script = apply_package(use, address)
        r = execute(link_checkpoint(script, self.idle), self.facts, 1)
        self.assertEqual(r["words"], RETURN)
        self.assertEqual(r["trace"][0]["origin"], SWAP_OFFER)

    def test_typecheck_latent_bodies_environments_and_fuel(self):
        identity = {"lam": ["Script", {"var": 0}]}
        expr = {"app": [identity, {"script": "id"}]}
        with self.assertRaisesRegex(ValueError, "depth budget"):
            form_package(expr, [], 1)
        self.assertEqual(form_package(expr, [], 2), {"pool": [], "value": [0, [0]]})
        for source in ({"var": 0}, {"lam": ["Script", {"var": 1}]},
                       {"app": [identity, {"addr": "now"}]},
                       {"lam": ["Addr", {"do": [{"script": "id"}, {"return": 21}]}]},
                       {"lam": ["Addr", {"addr": {"cap": 0}}]},
                       {"script": {"if": ["now", 0, 7, "id", {"do": [{"cap": 0}, {"return": 0}]}]}}):
            with self.subTest(source=source), self.assertRaises(ValueError):
                form_package(source, [])

        closure = form_package({"app": [CHOOSER, SAVED]}, [self.swap[0]])
        mistyped = deepcopy(closure)
        mistyped["value"][3] = [[1, [0, 0]]]
        with self.assertRaisesRegex(ValueError, "expected type"):
            package_type(read_package(package_words(mistyped)))


if __name__ == "__main__":
    unittest.main()
