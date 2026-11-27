"""A pointwise or pairwise witness cannot close a uniform hole."""

from itertools import combinations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.mesh import Mesh, local_member


OWNER, SOLVER = 1, 2
HISTORY, CHECKS, INVENTORY = 30, 40, 50
BUILDER, CLOCK, GROUP, TARGET = 1, 2, 5, 70
PLATFORMS = {10: [7, 11], 20: [11, 13], 30: [7, 13]}


class ImpossibleCommonWitness(unittest.TestCase):
    def test_pairwise_compatible_platforms_keep_the_guarded_hole_open(self):
        # Each pair supports a shared artifact. The intersection of all
        # three is empty, even with the full published inventory available.
        choices = [set(xs) for xs in PLATFORMS.values()]
        self.assertTrue(all(left & right for left, right in combinations(choices, 2)))
        self.assertEqual(set.intersection(*choices), set())
        with TemporaryDirectory() as directory:
            members = {w: local_member(w, Path(directory) / f"{w}.sqlite") for w in (OWNER, SOLVER)}
            with Mesh(members) as mesh:
                mesh.invoke(SOLVER, {"op": "publish", "root": CHECKS, "entries": [[1, 0, 1]]})
                mesh.invoke(SOLVER, {"op": "publish-witnesses", "root": INVENTORY,
                                     "candidates": sorted(set.union(*choices))})
                events = [{"id": event, "time": time, "group": GROUP, "site": event,
                           "demand": [SOLVER, CHECKS, 1, 0, 1], "accepts": values}
                          for time, (event, values) in enumerate(PLATFORMS.items(), 1)]
                mesh.invoke(OWNER, {"op": "publish-history", "root": HISTORY, "events": events,
                                    "edges": []})
                program = [
                    {"ask": {"world": SOLVER, "root": CHECKS, "method": 1, "arg": 0}},
                    {"stage": {"history": HISTORY, "level": 3, "group": GROUP,
                               "quantifier": "all", "key": TARGET, "value": 99, "cite": [0]}},
                    {"await-common": {"world": SOLVER, "root": INVENTORY, "anchor": 10, "cite": []}},
                    {"put": {"key": 0, "version": 0, "value": {"witness": 0}, "cite": []}},
                    {"regraft": {}},
                ]
                mesh.invoke(OWNER, {"op": "start", "branch": BUILDER, "program": program})
                mesh.invoke(OWNER, {"op": "grant", "branch": BUILDER, "key": TARGET})
                receipt = mesh.advance(OWNER, BUILDER)["statement"]
                old = mesh.advance(OWNER, BUILDER)["historical"]
                self.assertTrue(old["ready"])
                mesh.invoke(OWNER, {"op": "start", "branch": CLOCK, "program": [
                    {"refoliate": {"target": BUILDER, "level": 3, "rank": 1, "cite": []}}
                ]})
                mesh.invoke(OWNER, {"op": "allow-observer", "branch": BUILDER, "editor": CLOCK})
                current = mesh.advance(OWNER, CLOCK)["current"]
                self.assertEqual(current["members"], old["members"])
                self.assertEqual({rank for _, rank in current["ranks"]}, {1})
                self.assertTrue(current["ready"])
                result = mesh.advance(OWNER, BUILDER)
                self.assertEqual((result["op"], result["reason"]), ("witness-blocked", "no-offer"))

            # Each vat reopens independently. The original receipt still
            # establishes all three ordinary release checks. A separate
            # guarded instruction still requires one image for all platforms.
            with Mesh(members) as mesh:
                result = mesh.advance(OWNER, BUILDER)
                self.assertEqual((result["op"], result["reason"]), ("witness-blocked", "no-offer"))
                state = mesh.invoke(OWNER, {"op": "inspect", "branch": BUILDER})
                self.assertEqual((state["rows"], state["pc"]), ([receipt], 2))
                self.assertEqual(state["proposal"]["historical"], old)
                self.assertTrue(state["proposal"]["current"]["ready"])
                self.assertEqual(state["objects"], [])
                self.assertEqual([(hole["status"], hole["fill"]) for hole in state["holes"]],
                                 [("blocked", None)])
                receipts = [e for e in state["events"] if e["op"] == "witness-blocked"]
                self.assertEqual(len(receipts), 1)
                self.assertEqual(receipts[0]["question"]["claim"]["cases"],
                                 [[event, values] for event, values in PLATFORMS.items()])
                self.assertIsNone(mesh.invoke(OWNER, {"op": "target", "key": TARGET}))

                # Culling the anchor discharges the universal vacuously.
                # A missing deployment decision still has no executable value.
                mesh.invoke(OWNER, {"op": "start", "branch": 3, "program": [
                    {"refoliate": {"target": BUILDER, "level": 3, "rank": 4, "cite": []}}
                ]})
                mesh.invoke(OWNER, {"op": "allow-observer", "branch": BUILDER, "editor": 3})
                empty = mesh.advance(OWNER, 3)["current"]
                self.assertEqual((empty["members"], empty["ready"]), ([], True))
                blocked = mesh.advance(OWNER, BUILDER)
                self.assertEqual((blocked["op"], blocked["reason"]), ("witness-blocked", "hidden-anchor"))
                self.assertIsNone(mesh.invoke(OWNER, {"op": "target", "key": TARGET}))


if __name__ == "__main__":
    unittest.main()
