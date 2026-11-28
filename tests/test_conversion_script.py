"""Control-flow lowering, historical phase selection and native checkpoint replay."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from calculus.script import compile_script, execute, initial_checkpoint, receipt_words, script_packet
from runtime.language import NativeKernel
from examples.historical_conversion import IDLE_OFFER, RETURN, SOURCE, SWAP_OFFER, WARRANT


class ConversionScriptTests(unittest.TestCase):
    def setUp(self):
        self.source = load(SOURCE)
        self.facts = self.source["facts"]
        self.initial = initial_checkpoint(self.source["program"], self.source["request"])

    def test_relative_joins_and_phase_names(self):
        code = self.initial["code"]
        self.assertEqual(code[2][:2], [0, 1])
        self.assertEqual(code[3:], [[1, 1, 4, 2, 5], [1, 0, 4, 3, 2], [0, 0, 3, 21],
                                    [2, 1], [0, 0, 3, 30], [2, 0]])
        self.assertEqual(compile_script({"if": ["now", 0, 0, "id", "id"]}), [[1, 0, 0, 0, 1], [2, 0]])
        with self.assertRaises(ValueError):
            compile_script({"do": [{"past": False}, {"capture": 1}]})
        with self.assertRaises(ValueError):
            initial_checkpoint("id", dict(self.source["request"], facts=[]))

    def test_refuel_every_cut_and_retry(self):
        full = execute(self.initial, self.facts, 4)
        self.assertEqual((full["status"], full["words"]), ("done", RETURN))
        self.assertEqual(receipt_words(full), NativeKernel().packet(script_packet(self.initial, self.facts, 4)))
        for fuel in range(5):
            part = execute(self.initial, self.facts, fuel)
            again = execute(part["checkpoint"], self.facts, 4 - fuel)
            self.assertEqual(full, again)
        self.assertEqual([e["phase"] for e in full["trace"]], ["now", "now", {"past": 0}, "now"])
        self.assertEqual([e["result"] for e in full["trace"]], [[5, 0], IDLE_OFFER, SWAP_OFFER, RETURN])

        issued = execute(self.initial, self.facts, 3)
        denied = execute(issued["checkpoint"], [f for f in self.facts if f != WARRANT], 1)
        self.assertEqual((denied["status"], denied["detail"], denied["remaining_fuel"]),
                         ("refused", [6, 1, *WARRANT], 0))
        self.assertEqual(denied["checkpoint"], issued["checkpoint"])
        self.assertEqual(execute(denied["checkpoint"], self.facts, 1), full)

    def test_changed_clock_selects_other_return(self):
        program = deepcopy(self.source["program"])
        program["seq"][2]["do"][1]["issue"]["donors"][0]["clock"] = ["idle"]
        image = initial_checkpoint(program, self.source["request"])
        paused = execute(image, self.facts, 3)
        self.assertEqual((paused["checkpoint"]["pc"], paused["words"]), (7, IDLE_OFFER))
        final = execute(paused["checkpoint"], self.facts, 1)
        self.assertEqual(final["words"], [1, 7, 0, 0, 2, 12, 12, 30, 30, 30])

    def test_missing_cut_and_wrong_phase_have_distinct_costs(self):
        for name, program, fuel, status, remaining, detail in (
                ("missing guard", {"if": [{"past": 0}, 0, 1, "id", "id"]}, 1, "missing-cut", 1, []),
                ("missing action", {"do": [{"past": 0}, {"capture": 1}]}, 0, "missing-cut", 0, []),
                ("empty field", {"if": ["now", 9, 1, {"do": ["now", {"return": 0}]}, "id"]},
                 0, "done", 0, []),
                ("wrong phase", {"do": ["now", {"return": 12}]}, 2, "refused", 1, [2])):
            with self.subTest(name=name):
                image = initial_checkpoint(program, self.source["request"])
                result = execute(image, self.facts, fuel)
                self.assertEqual((result["status"], result["remaining_fuel"], result["detail"]),
                                 (status, remaining, detail))
                self.assertEqual(result["trace"], [])

    def test_native_rejects_torn_return_checkpoint(self):
        issued = execute(self.initial, self.facts, 3)["checkpoint"]
        issued["path"][0][0] = 0  # This issue selected the older capture.
        with self.assertRaisesRegex(ValueError, "rejected the script packet"):
            execute(issued, self.facts, 1)


if __name__ == "__main__":
    unittest.main()
