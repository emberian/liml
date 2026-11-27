"""Quoted evidence in a telescope, checked by the native resident-calculus worker."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from calculus.check import check, load, packet


EXAMPLES = ROOT / "calculus/examples"
QUOTE = EXAMPLES / "quote-ground.json"
INSTALL = EXAMPLES / "install-ground.json"


class ResidentCalculusTests(unittest.TestCase):
    def test_published_quote_and_a_negative_instantiation(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "quoted.json"
            cli = [sys.executable, "-m", "calculus.check"]
            published = subprocess.run(cli + [str(QUOTE)], cwd=ROOT, text=True, capture_output=True, check=True)
            path.write_text(published.stdout)
            command = cli + [str(INSTALL), "--quote", str(path)]
            first = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=True)
            self.assertTrue(json.loads(first.stdout)["accepted"])
            # Recheck the package under the caller's current assumptions.
            mismatch = load(INSTALL)
            mismatch["facts"] = [[101, 12, 23]]
            invalid = Path(temp) / "other-question.json"
            invalid.write_text(json.dumps(mismatch))
            refused = subprocess.run(cli + [str(invalid), "--quote", str(path)], cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(refused.returncode, 1, refused.stderr)
            self.assertFalse(json.loads(refused.stdout)["accepted"])

    def test_instantiation_lifts_open_arguments_under_a_let(self):
        quote = check(load(QUOTE))["quote"]
        # D = extra : Nat, proof : Ground(101,q), q : Nat in newest-first form.
        op = {"op": "instantiate", "context": ["Nat", *quote["context"]],
              "arguments": [{"var": 1}, {"var": 2}], "type": {"ground": [{"lit": 101}, {"var": 2}]}}
        self.assertTrue(check(op, quotation=quote)["accepted"])
        op["type"] = {"ground": [{"lit": 101}, {"var": 0}]}
        self.assertFalse(check(op, quotation=quote)["accepted"])

    def test_quotation_is_rechecked_and_unused_hypotheses_must_be_types(self):
        valid = check(load(QUOTE))["quote"]
        op = load(INSTALL)
        self.assertFalse(check(op, quotation={**valid, "term": {"var": 5}})["accepted"])
        self.assertFalse(check({"op": "check", "context": [{"ground": [{"lit": 101}, {"var": 0}]}],
                                "term": {"lit": 0}, "type": "Nat"})["accepted"])

    def test_run_requires_closed_destination_and_returns_its_grounded_value(self):
        quote = check(load(QUOTE))["quote"]
        op = {**load(INSTALL), "op": "run"}
        self.assertEqual(check(op, quotation=quote)["value"], 23)
        op["context"] = ["Nat"]
        self.assertTrue(check({**op, "op": "instantiate"}, quotation=quote)["accepted"])
        self.assertFalse(check(op, quotation=quote)["accepted"])

    def test_conversion_identifies_arithmetic_indices_and_rejects_wrong_index(self):
        data = load(EXAMPLES / "convert-ground.json")
        self.assertTrue(check(data)["accepted"])
        self.assertFalse(check({**data, "op": "check"})["accepted"])
        data["type"]["ground"][1]["add"][0] = {"lit": 7}
        self.assertFalse(check(data)["accepted"])

    def test_surface_distinguishes_bad_input_from_an_uninhabited_judgment(self):
        data = {"op": "check", "context": [], "term": {"var": True}, "type": "Nat"}
        with self.assertRaises(ValueError):
            packet(data)
        data["term"] = {"var": 0}
        self.assertFalse(check(data)["accepted"])


if __name__ == "__main__":
    unittest.main()
