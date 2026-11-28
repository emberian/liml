from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import check, load


class CapsuleCalculusTests(unittest.TestCase):
    def test_edited_future_uses_replies_clocks_and_current_grants(self):
        request = load(ROOT / "calculus/examples/resume-capsule.json")
        unchanged = check(dict(request, revised=request["program"]))
        moved = check(request)
        self.assertEqual((unchanged["status"], unchanged["value"]), ("value", 46))
        self.assertEqual((moved["status"], moved["grant"], moved["value"]), ("wrote", 5, 146))
        self.assertEqual(moved["prefix"], request["facts"])
        denied = check(dict(request, grants=[]))
        self.assertEqual((denied["status"], denied["prefix"]), ("denied", moved["prefix"]))

        retimed = [request["facts"][0], [20, 41, 1]]
        self.assertEqual(check(dict(request, facts=retimed))["value"], 148)
        stale = check(dict(request, facts=retimed, prefix=moved["prefix"]))
        self.assertEqual((stale["status"], stale["offset"], stale["prefix"]), ("stale", 1, retimed[:1]))
        revised = list(request["revised"])
        revised[1] = {"ask": dict(revised[1]["ask"], key=21)}
        changed = check(dict(request, revised=revised, prefix=moved["prefix"]))
        self.assertEqual((changed["status"], changed["offset"], changed["prefix"]), ("edit", 1, retimed[:1]))

    def test_consumed_prefix_is_free_and_loops_can_park_at_zero_budget(self):
        loop = [{"ask": {"key": 9, "cases": [], "default": 0}}]
        row = [9, 3, 0]
        call = dict(op="resume-capsule", program=loop, facts=[row], budget=2)
        first = check(call)
        self.assertEqual((first["status"], first["pc"], first["prefix"]), ("yield", 0, [row] * 2))
        later = check(dict(call, budget=1, prefix=first["prefix"]))
        self.assertEqual(later["prefix"], [row] * 3)
        missing = check(dict(call, budget=0, facts=[]))
        self.assertEqual((missing["status"], missing["key"], missing["prefix"]), ("parked", 9, []))
        ambiguous = check(dict(call, facts=[row, row]))
        self.assertEqual(ambiguous["status"], "bad")


if __name__ == "__main__":
    unittest.main()
