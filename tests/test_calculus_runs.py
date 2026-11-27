import os
from pathlib import Path
import shutil
import unittest

from calculus.run import ROOT, load, program, run


class ResidentProgramSource(unittest.TestCase):
    def test_only_closed_grammar_reaches_hol(self):
        for bad in ({"return": {"lit": True}}, {"ask": {"lit": -1}}, {"ml": "value"},
                    {"reclock": {"var": "0)"}}, {"test": [{"lit": 1}]}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                program(bad)


def configured():
    default = str(Path(os.environ["HOLDIR"]) / "bin/hol") if "HOLDIR" in os.environ else "hol"
    return shutil.which(os.environ.get("HOL", default)) and (
        ROOT / "hol/.hol/objs/dynamicVatModelTheory.uo"
    ).exists()


@unittest.skipUnless(configured(), "requires built dynamicVatModelTheory and HOL")
class ResidentProgramExecution(unittest.TestCase):
    def test_carried_proofs_change_which_continuation_can_write(self):
        growth = load(ROOT / "calculus/examples/await-growth.json")
        direct = run(growth, start="direct")
        visited = run(growth, start="visited")
        self.assertTrue(direct["scoped"] and visited["scoped"])
        for field in ("cut", "grant_epoch", "grant_enabled", "version", "written"):
            self.assertEqual(direct["initial"][field], visited["initial"][field])
        def carried_conclusion(world):
            return world["proof_log"][world["current_proof"]]["VatProof"][:3]
        self.assertEqual(carried_conclusion(direct["initial"]), [0, [[11, [23]]], 23])
        self.assertEqual(carried_conclusion(direct["initial"]), carried_conclusion(visited["initial"]))
        cold, = direct["runs"]
        warm, = visited["runs"]
        self.assertEqual(cold["outcome"], {"Parked": 1})
        self.assertEqual(warm["outcome"], {"Returned": 23})
        self.assertIsNone(cold["world"]["written"])
        self.assertEqual(warm["world"]["written"], 23)
        self.assertEqual([m["Performed"][0] for m in cold["trace"]], ["DReclock", "DAwait"])
        self.assertEqual([m["Performed"][0] for m in warm["trace"]], ["DReclock", "DAwait", "DRegraft"])

    def test_authored_histories_carry_distinct_journals_and_lexical_answers(self):
        histories = load(ROOT / "calculus/examples/branch-histories.json")
        grow = {"bind": [{"reclock": {"lit": 1}}, {"bind": [
            {"await": {"var": 1}}, {"regraft": {"var": 0}}]}]}
        direct, visited = run(grow, carry=histories)["carries"]
        self.assertEqual(direct["prefix"]["outcome"], {"Returned": 23})
        self.assertEqual(visited["prefix"]["outcome"], direct["prefix"]["outcome"])
        self.assertIn({"Arm": False}, direct["prefix"]["trace"])
        self.assertIn({"Arm": True}, visited["prefix"]["trace"])
        self.assertEqual([x["outcome"] for x in direct["resumptions"]], [{"Parked": 1}])
        self.assertEqual([x["world"]["written"] for x in visited["resumptions"]], [23])
        stopped = {"alt": [{"await": {"lit": 23}}, {"test": [{"lit": 0}, {"lit": 1}]}]}
        early = run({"return": {"var": 0}}, carry=stopped)["carries"]
        self.assertEqual([c["prefix"]["outcome"] for c in early], [{"Parked": 0}, {"Refused": 0}])
        self.assertEqual([c["resumptions"] for c in early], [[], []])

    def test_branch_receipts_and_scope(self):
        choice = {"alt": [{"return": {"lit": 23}}, {"test": [{"lit": 1}, {"lit": 2}]}]}
        left, right = run(choice)["runs"]
        self.assertEqual(left["trace"], [{"Arm": False}])
        self.assertEqual(right["trace"], [{"Arm": True}])
        self.assertEqual(left["outcome"], {"Returned": 23})
        self.assertEqual(right["outcome"], {"Refused": 0})
        self.assertFalse(run({"regraft": {"var": 0}})["scoped"])
