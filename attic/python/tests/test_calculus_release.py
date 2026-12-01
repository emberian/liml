"""The dependent quotation must retain its run, proof scope and grant key."""
import unittest

from examples.calculus_release import exercise
from runtime.language import NativeKernel


class GrowingCutRelease(unittest.TestCase):
    def test_same_grown_cut_distinguishes_routes_and_rejects_replay(self):
        kernel = NativeKernel()
        left, right = exercise(kernel, kernel.packet)
        self.assertEqual(left["current_cases"], right["current_cases"])
        self.assertEqual([(r["query"], r["key"]) for r in (left, right)], [(0, 23), (1, 29)])
        for report in (left, right):
            with self.subTest(route=report["scope"]):
                self.assertEqual(report["type"]["ground"], [{"lit": 81}, {"lit": report["query"]}])
                self.assertEqual(report["pending"], {"state": "await", "requested": [2]})
                self.assertEqual(report["origin_only"]["state"], "refused-donor")
                self.assertEqual(report["other_route"]["state"], "refused-donor")
                self.assertEqual(report["revoked"], {"state": "revoked", "object": report["key"]})
                self.assertEqual(report["current"], {"state": "admitted", "object": report["key"]})
