"""Quoted evidence in a telescope, checked by the native resident-calculus worker."""
from decimal import Decimal
import json
import os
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

    def test_key_conversion_transports_evidence_with_visible_clock(self):
        data = load(EXAMPLES / "convert-request.json")
        empty = {**data, "clock": {**data["clock"], "suffix": []}}
        for doc, code in ((data, 7), (empty, 1)):
            result = check(doc)
            self.assertEqual((result["key"], result["port"], result["clock_code"], result["value"]),
                             (13, 0, code, code))

        crossed = {**data, "clock": {**data["clock"], "suffix": ["swap"]}}
        # An authorized warrant alone cannot supply the reply at the destination.
        crossed["facts"] = [*data["facts"], [1, 13, 41]]
        self.assertFalse(check(crossed)["accepted"])
        crossed["facts"].append([3, 13, 23])
        self.assertEqual(check(crossed)["value"], 3)

        # This key agrees at q=12 alone. The conversion is an open judgment.
        only_here = {**data, "key": {**data["key"], "to": {"lit": 13}},
                     "continuation": {"term": {"var": 2}, "type": "Nat"}}
        self.assertFalse(check(only_here)["accepted"])

    def test_exchange_schedule_preserves_the_cut_between_the_words(self):
        data = load(EXAMPLES / "convert-request.json")
        data["clock"] = {"start": 0, "prefix": ["swap", "idle"], "suffix": ["swap", "idle"]}
        data["facts"].extend([[1, 13, 41], [3, 13, 23]])
        for schedule, code in (("exact", 21), ("exchange", 26)):
            result = check({**data, "schedule": schedule})
            self.assertEqual((result["key"], result["port"], result["clock_code"], result["value"]),
                             (13, 0, code, code))
            # The warrant at the prefix endpoint is still required in both modes.
            missing = [row for row in data["facts"] if row != [1, 13, 41]]
            self.assertFalse(check({**data, "schedule": schedule, "facts": missing})["accepted"])

    def test_swapped_request_moves_warrant_forward_and_pulls_reply_back(self):
        request = load(EXAMPLES / "transport-request.json")
        result = check(request)
        names = ("key", "source_port", "port", "clock_code", "source_warrant",
                 "warrant", "source_reply", "reply", "value")
        self.assertEqual(tuple(result[name] for name in names), (13, 0, 1, 3, 100, 101, 200, 201, 200))

        # Keep all the other facts, but try the untransported ticket at one endpoint.
        for moved, copied in (([1, 13, 101], [1, 13, 100]), ([2, 13, 200], [2, 13, 201])):
            with self.subTest(ticket=copied):
                facts = [copied if row == moved else row for row in request["facts"]]
                self.assertFalse(check({**request, "facts": facts})["accepted"])

    def test_long_clock_survives_library_and_json_round_trip(self):
        doc = load(EXAMPLES / "convert-request.json")
        steps = 14285
        doc["clock"]["suffix"] = ["idle"] * steps
        expected = 1 << steps
        limit_before = getattr(sys, "get_int_max_str_digits", lambda: None)()
        self.assertEqual(check(doc)["clock_code"], expected)
        self.assertEqual(getattr(sys, "get_int_max_str_digits", lambda: None)(), limit_before)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "long-clock.json"
            path.write_text(json.dumps(doc))
            result = subprocess.run([sys.executable, "-m", "calculus.check", str(path)], cwd=ROOT,
                                    env={**os.environ, "PYTHONINTMAXSTRDIGITS": "640"}, text=True,
                                    capture_output=True, check=True)
        output = json.loads(result.stdout, parse_int=lambda text: int(Decimal(text)))
        self.assertEqual((output["clock_code"], output["value"]), (expected, expected))

    def test_surface_distinguishes_bad_input_from_an_uninhabited_judgment(self):
        data = {"op": "check", "context": [], "term": {"var": True}, "type": "Nat"}
        with self.assertRaises(ValueError):
            packet(data)
        data["term"] = {"var": 0}
        self.assertFalse(check(data)["accepted"])

    def test_growing_family_checks_gluing_as_open_programs(self):
        request = load(EXAMPLES / "grow-request.json")
        self.assertEqual(check(request)["missing"], [7, 9])
        self.assertEqual(check(dict(request, select={"fresh": 9}))["missing"], [9])
        old = check(dict(request, select={"old": 2}))
        self.assertEqual((old["status"], old["value"]), ("returned", 3))

        donor = {"case": 7, "clock": ["swap"], "term": {"add": [{"lit": 0}, {"var": 2}]}}
        request["donors"] = [donor]
        self.assertEqual(check(request)["missing"], [9])
        inherited = check(dict(request, select={"fresh": 7}))
        self.assertEqual(inherited, dict(old, select={"fresh": 7}))

        # Both return 3 here. A constant fails to extend the old observation
        # of the clock across the whole telescope. A different word also fails
        # when the two words have precisely the same action on the tickets.
        for different in (dict(donor, term={"lit": 3}), dict(donor, clock=["idle", "swap"])):
            conflict = dict(request, donors=[different])
            self.assertEqual(check(conflict)["seam"], [2, 7])
            self.assertEqual(check(dict(conflict, select={"fresh": 7}))["status"], "conflict")
            self.assertEqual(check(dict(conflict, select={"old": 2})), old)

    def test_ready_family_still_needs_current_ticket_authority(self):
        request = load(EXAMPLES / "grow-request.json")
        # The tags on the two shores may share a numeric name.
        request["fresh"] = [2]
        request["seams"] = [[2, 2]]
        request["donors"] = request["old"].copy()
        self.assertEqual(check(request)["status"], "ready")
        select = {"fresh": 2}
        returned = check(dict(request, select=select))
        self.assertEqual((returned["warrant"], returned["source_reply"]), (101, 200))
        request["facts"].remove([1, 13, 101])
        self.assertEqual(check(request)["status"], "ready")
        self.assertEqual(check(dict(request, select=select))["status"], "refused")
        duplicate = dict(request, donors=request["donors"] * 2)
        self.assertEqual(check(duplicate)["status"], "refused")

    def test_donated_ground_result_uses_the_converted_key_and_pulled_reply(self):
        request = load(EXAMPLES / "grow-request.json")
        evidence = load(EXAMPLES / "transport-request.json")["continuation"]
        request["type"] = evidence["type"]
        request["old"][0]["term"] = evidence["term"]
        request["donors"] = [dict(request["old"][0], case=7)]
        request["select"] = {"fresh": 7}
        result = check(request)
        self.assertEqual((result["key"], result["reply"], result["value"]), (13, 201, 200))
        self.assertEqual(result["type"], evidence["type"])
        request["donors"][0]["term"] = {"lit": 200}
        self.assertEqual(check(request)["status"], "refused")

    def test_inheritance_copies_the_whole_callback_and_checks_every_incident_seam(self):
        request = load(EXAMPLES / "grow-request.json")
        request["old"][0]["clock"] = [["swap"], ["idle"]]
        request["schedule"] = "exchange"
        selected = dict(request, select={"fresh": 7})
        reference = dict(selected, inherit=[[2, 7]])
        explicit = dict(selected, donors=[dict(selected["old"][0], case=7)])
        self.assertEqual(packet(reference), packet(explicit))
        self.assertEqual(check(reference)["value"], 5)
        self.assertEqual(check(dict(request, inherit=[[2, 7]]))["missing"], [9])
        self.assertEqual(check(dict(reference, facts=request["facts"][:-1]))["status"], "refused")

        reference["old"].append(dict(reference["old"][0], case=4, term={"lit": 5}))
        reference["seams"].append([4, 7])
        self.assertEqual(check(reference)["seam"], [4, 7])
        with self.assertRaises(ValueError):
            packet(dict(reference, inherit=[[4, 9]]))

    def test_resuming_exchange_keeps_boundaries_in_archived_prefix(self):
        data = load(EXAMPLES / "convert-request.json")
        data["facts"].extend([[1, 13, 41], [3, 13, 23]])
        data["schedule"] = "exchange"
        data["clock"] = {"start": 0, "prefix": [["swap"], ["idle"]], "suffix": []}
        self.assertEqual(check(data)["value"], 5)
        data["clock"]["prefix"] = ["swap", "idle"]
        self.assertEqual(check(data)["value"], 6)
        data["schedule"] = "exact"
        self.assertEqual(check(data)["value"], 5)


if __name__ == "__main__":
    unittest.main()
