"""Competing changes to a receiving snapshot cannot publish both outcomes."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest
from unittest.mock import patch

from runtime import environment_store
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


class QueryCutRace(unittest.TestCase):
    def test_one_cut_wins_after_both_readers_have_computed(self):
        with TemporaryDirectory() as directory:
            db = Path(directory) / "vat.sqlite"
            world, branch = 10, 1
            def turn(data):
                with closing(Store(db, world, NativeKernel())) as store:
                    return store.turn(data)
            for root, value in [(4, 40), (5, 50)]:
                turn({"op": "publish", "root": root, "entries": [[0, 0, value]]})
            start = turn({"op": "start-environment-query", "branch": branch, "source": {
                "leaves": {"x": ["Nat", "Nat"]}, "programs": []},
                "query": "x", "argument": 0, "cut": [["x", 0, 4, 0]]})
            candidate, rendezvous = environment_store._candidate, Barrier(2)
            def computed(*args):
                result = candidate(*args)
                rendezvous.wait(timeout=15)
                return result
            def change(cut):
                try:
                    return turn({"op": "renew-environment-query", "branch": branch,
                                 "ticket": start["ticket"], "cut": cut})
                except Refused as e:
                    self.assertIn("stale or foreign", str(e))
                    return None
            with patch.object(environment_store, "_candidate", computed), ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(change, [[], [["x", 0, 5, 0]]]))
            winners = [result for result in results if result is not None]
            self.assertEqual(len(winners), 1)
            final = turn({"op": "inspect-environment-query", "branch": branch})
            self.assertEqual(winners[0]["ticket"], final["ticket"])
            self.assertEqual(final["ticket"]["revision"], 1)
            self.assertEqual(final["value"], winners[0]["value"])
