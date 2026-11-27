"""Check how custody and proof namespaces constrain an otherwise valid payment."""
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.maintenance_escrow import (
    BALANCES, BRANCH, DEADLINE, INVENTORY, OFFER, SHIP, WET, issue, members, terms,
)
from runtime.mesh import Mesh
from test_resident_store import concurrent_requests


class EscrowPolicyTests(unittest.TestCase):
    def test_two_independent_reservations_refund_the_same_payer_once_each(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as a, Mesh(members(directory)) as b:
            issue(a)
            other = dict(terms(), key=OFFER + 1, branch=BRANCH + 1, ceiling=4,
                         quotes=[dict(id=31, payee=4, amount=3)])
            b.invoke(SHIP, {"op": "start", "branch": other["branch"], "program": []})
            b.invoke(SHIP, {"op": "grant", "branch": other["branch"], "key": other["key"]})
            b.invoke(SHIP, {"op": "escrow-reserve", **other})
            full = a.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual((dict(full["balances"])[1], full["held"], full["total"]), (0, 12, 12))
            b.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE + 1})
            for _ in range(2):
                refunds = concurrent_requests(
                    lambda: a.invoke(SHIP, {"op": "escrow-release", "key": OFFER}),
                    lambda: b.invoke(SHIP, {"op": "escrow-release", "key": other["key"]}))
                self.assertEqual([res["status"] for res in refunds], ["refunded", "refunded"])
                book = b.invoke(SHIP, {"op": "escrow-ledger"})
                self.assertEqual((book["balances"], book["held"], book["total"]), (BALANCES, 0, 12))

    @unittest.skipUnless(configured(), "requires the real Candle prover")
    def test_admissible_quote_for_another_inventory_or_anchor_cannot_take_the_reservation(self):
        for change in (dict(root=INVENTORY+1), dict(anchor=WET)):
            with self.subTest(change=change), TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
                issue(mesh, reservation=dict(terms(), **change))
                filled = mesh.advance(SHIP, BRANCH)
                self.assertEqual((filled["op"], filled["witness"]), ("witness-filled", 17))
                before = mesh.invoke(SHIP, {"op": "escrow-ledger"})
                self.assertIsNone(before["offers"][0]["accepted"])
                self.assertEqual(mesh.advance(SHIP, BRANCH)["reason"], "escrow-witness")
                self.assertIsNone(mesh.invoke(SHIP, {"op": "target", "key": OFFER}))
                self.assertEqual(mesh.invoke(SHIP, {"op": "escrow-ledger"}), before)


if __name__ == "__main__":
    unittest.main()
