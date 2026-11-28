"""Hygiene for linked closures and historical references under dissimilar branch lengths."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from calculus.function_link import decode_ref, join_tree, linked_rows, link_tree, rebase_value
from calculus.script import execute, initial_checkpoint
from examples.historical_conversion import SOURCE


class FunctionLinkTests(unittest.TestCase):
    def test_rebase_closure_body_and_nested_environment(self):
        cap, shifted, rel = [1, 0], [1, 2], [0, 3]

        def function(slot):
            guard = [7, [4, slot], 4, 2, [3, [1, slot, [3, 21], [0]]], [3, [0]]]
            literal = [2, slot, 1, 5, [1, rel, [3, 30], [0]], [0]]
            body = [1, "Addr", [6, guard, [2, [1, "Addr", [5, [0, 0], [3, 21]]], [4, rel]]]]
            return [2, "Script", body,
                    [[2, "Addr", [4, slot], [[1, slot]]], [0, literal], [1, rel]]]

        self.assertEqual(rebase_value(function(cap), 2), function(shifted))

    def test_shared_continuation_has_one_phase_per_arm(self):
        cap0, cap1 = [1, 0], [1, 1]
        branch = [2, [0, 0], 4, 2, [1, cap0, [3, 21], [0]], [0]]
        tree = join_tree(branch, [1, cap1, [3, 30], [0]])
        code, refs = linked_rows(tree, 1, 2)
        self.assertEqual(code, [[1, 0, 4, 2, 3], [0, 1, 3, 21], [0, 3, 3, 30],
                                [2, 1], [0, 2, 3, 30]])
        self.assertEqual(refs, [[0, 0], cap0, cap1, None, cap1])

        doc = load(SOURCE)
        initial = initial_checkpoint(doc["program"], doc["request"])
        issued = execute(initial, doc["facts"], 3)
        swap, idle = issued["checkpoint"]["history"][:2]
        for current, labels in ((idle, [cap0, cap1]), (swap, [cap1])):
            image = {"code": code, "history": [current, swap, idle], "path": [], "pc": 0}
            done = execute(image, doc["facts"], 2)
            self.assertEqual((done["status"], done["words"][-1]), ("done", 30))
            recovered = [decode_ref(event[0], 1 + i, 2)
                         for i, event in enumerate(reversed(done["checkpoint"]["path"]))]
            self.assertEqual(recovered, labels)

        missing = {"code": link_tree([1, [0, 1], [3, 21], [0]], 1, 2), "history": [idle, swap, idle],
                   "path": [], "pc": 0}
        denied = execute(missing, doc["facts"], 1)
        self.assertEqual((denied["status"], denied["remaining_fuel"]), ("missing-cut", 1))
        with self.assertRaisesRegex(ValueError, "outside"):
            link_tree([1, [1, 2], [3, 21], [0]], 1, 2)


if __name__ == "__main__":
    unittest.main()
