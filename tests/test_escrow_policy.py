"""Check how custody and proof namespaces constrain an otherwise valid payment."""
import sys
import unittest
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.maintenance_escrow import (
    ANCHOR, BALANCES, BRANCH, DEADLINE, DEMAND, GROUP, HISTORY, INVENTORY, OFFER, SHIP,
    WET, YARD, issue, members, terms,
)
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store
from test_resident_store import concurrent_requests


class EscrowPolicyTests(unittest.TestCase):
    def test_stale_sibling_prevents_latching_the_selected_live_quote(self):
        # Only Candle's returned proof identities are fixtures. The normal
        # owner turn, native claim checker, clock and escrow ledger all run.
        with closing(Store(":memory:", SHIP, NativeKernel())) as owner:
            def send(op, **kw):
                return owner.turn({"op": op, "branch": BRANCH, **kw})

            def fill(witness, identity):
                question = send("tick")["question"]
                with patch("candle.common.verify", return_value=identity):
                    result = send("deliver-witness", reply={
                        "question": question, "witness": witness, "proof": {}})
                self.assertEqual(result["op"], "witness-filled")
                return question["claim"]["cases"]

            events = [dict(id=ANCHOR, time=1, site=1, group=GROUP, demand=DEMAND, accepts=[17, 23]),
                      dict(id=WET, time=2, site=2, group=GROUP, demand=DEMAND, accepts=[17])]
            send("publish-history", root=HISTORY, events=events, edges=[])
            await_quote = {"await-common": {"world": YARD, "root": INVENTORY, "anchor": ANCHOR, "cite": []}}
            _, root, method, arg, answer = DEMAND
            program = [
                {"ask": {"world": YARD, "root": root, "method": method, "arg": arg}},
                {"stage": {"key": OFFER, "value": 0, "history": HISTORY, "level": 2,
                           "group": GROUP, "quantifier": "all", "cite": [0]}},
                await_quote,
                {"refoliate": {"target": BRANCH, "rank": 1, "level": 2, "cite": []}},
                await_quote,
                {"regraft": {"value": {"witness": 1}}},
            ]
            send("start", program=program)
            send("grant", key=OFFER)
            send("escrow-genesis", balances=BALANCES)
            send("escrow-reserve", **terms())
            send("deliver", statement=send("tick")["question"] + [answer])
            self.assertEqual(send("tick")["op"], "stage")
            self.assertEqual(fill(23, "a" * 64), [[ANCHOR, [17, 23]]])
            self.assertEqual(send("tick")["op"], "refoliate")
            self.assertEqual(fill(17, "b" * 64), [[ANCHOR, [17, 23]], [WET, [17]]])
            # Binder 1 certifies quote 17 at this cut. Binder 0's old quote 23
            # fails for WET. A selected-binder-only implementation latches here.
            self.assertIsNone(send("escrow-ledger")["offers"][0]["accepted"])
            retry = send("tick")
            self.assertEqual(retry["op"], "ask-witness")
            self.assertEqual(send("inspect")["witness_pending"]["hole"], 0)
            send("escrow-clock", now=DEADLINE + 1)
            self.assertEqual(send("escrow-release", key=OFFER)["status"], "refunded")
            self.assertEqual(send("escrow-ledger")["balances"], BALANCES)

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
