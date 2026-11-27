"""One owner accounts for a maintenance quote throughout refoliation and restart."""

from contextlib import closing
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import configured
from examples.maintenance_escrow import (
    ANCHOR, BALANCES, BRANCH, DEADLINE, DRY, HISTORY, OFFER, SHIFT, SHIP, WET,
    issue, join_cases, members, run, terms,
)
from runtime.mesh import Mesh
from test_resident_store import concurrent_requests


class EscrowReservationTests(unittest.TestCase):
    def test_reserve_retry_preserves_supply_and_an_independent_guarded_write_cannot_spend(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            issue(mesh)
            before = mesh.invoke(SHIP, {"op": "escrow-ledger"})
            mesh.invoke(SHIP, {"op": "escrow-genesis", "balances": BALANCES})
            mesh.invoke(SHIP, {"op": "escrow-reserve", **terms()})
            with self.assertRaisesRegex(ValueError, "immutable"):
                mesh.invoke(SHIP, {"op": "escrow-genesis", "balances": [[1, 1200]]})
            mesh.invoke(SHIP, {"op": "grant", "key": OFFER + 1, "branch": BRANCH})
            with self.assertRaisesRegex(ValueError, "insufficient"):
                mesh.invoke(SHIP, {"op": "escrow-reserve", **dict(terms(), key=OFFER + 1)})
            # Another program may have its own grant, a provable empty universal,
            # and even the right quote ID. Payment needs the reservation's live receipt.
            other = 9
            mesh.invoke(SHIP, dict(op="start", branch=other, program=[
                {"stage": dict(history=HISTORY, group=900, level=4, quantifier="all",
                               key=OFFER, value=17, cite=[])}, {"regraft": {}}]))
            mesh.invoke(SHIP, {"op": "grant", "branch": other, "key": OFFER})
            self.assertEqual(mesh.advance(SHIP, other)["op"], "stage")
            self.assertEqual(mesh.advance(SHIP, other)["reason"], "escrow-witness")
            self.assertEqual(mesh.invoke(SHIP, {"op": "escrow-ledger"}), before)
            self.assertIsNone(mesh.invoke(SHIP, {"op": "target", "key": OFFER}))


@unittest.skipUnless(configured(), "requires the real Candle prover")
class MaintenanceEscrowTests(unittest.TestCase):
    def test_growing_panel_requests_only_the_shift_and_redeems_the_timely_composite_after_restart(self):
        for site, reading, witness, payee, price in (("wet", WET, 17, 3, 5), ("dry", DRY, 23, 4, 8)):
            with self.subTest(site=site), TemporaryDirectory() as directory:
                report = run(directory, site)
                self.assertEqual(report["initially_proved"], [ANCHOR, reading])
                self.assertEqual(report["asked_again"], [SHIFT])
                self.assertEqual(report["proved_at_payment"], [ANCHOR, reading, SHIFT])
                pay = report["payment"]
                self.assertEqual((pay["witness"], pay["payee"], pay["amount"], pay["refund"]),
                                 (witness, payee, price, 8 - price))
                self.assertEqual(pay["accepted_at"], DEADLINE)
                self.assertEqual(pay["proof"], report["proof"])
                self.assertEqual(len(report["proof"]), 64)
                self.assertEqual([case for case, _ in pay["claim"]["cases"]], [ANCHOR, reading, SHIFT])
                ledger = report["ledger"]
                self.assertEqual((ledger["now"], ledger["total"], ledger["held"]),
                                 (DEADLINE + 1, 12, 0))
                balances = dict(ledger["balances"])
                self.assertEqual((balances[1], balances[payee]), (12 - price, price))
                self.assertEqual(ledger["offers"][0]["status"], "paid")

    def test_replayed_proof_and_competing_regrafts_pay_only_once(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as a, Mesh(members(directory)) as b:
            issue(a)
            join_cases(a, 40, [ANCHOR, WET])
            ticket = a.send_witness(SHIP, BRANCH)
            self.assertFalse(a.receive_witness(ticket)["duplicate"])
            self.assertTrue(b.receive_witness(ticket)["duplicate"])
            child = 9
            a.invoke(SHIP, {"op": "fork", "branch": BRANCH, "child": child})
            b.invoke(SHIP, {"op": "grant", "branch": child, "key": OFFER})
            self.assertEqual(b.advance(SHIP, child)["reason"], "identity")
            opened = b.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual((dict(opened["balances"])[1], opened["held"], opened["total"]), (4, 8, 12))
            # Force a failure after settle's account writes and before the new target
            # is published. Both owner connections see the same rolled-back transaction.
            with closing(sqlite3.connect(Path(directory) / f"{SHIP}.sqlite", isolation_level=None)) as db:
                db.execute("""CREATE TRIGGER reject_test_publication BEFORE INSERT ON guarded_targets
                              BEGIN SELECT RAISE(ABORT, 'test publication failure'); END""")
                with self.assertRaisesRegex(ValueError, "test publication failure"):
                    a.advance(SHIP, BRANCH)
                self.assertIsNone(b.invoke(SHIP, {"op": "target", "key": OFFER}))
                self.assertEqual(b.invoke(SHIP, {"op": "escrow-ledger"}), opened)
                db.execute("DROP TRIGGER reject_test_publication")
            b.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE + 1})
            with self.assertRaisesRegex(ValueError, "timely accepted"):
                b.invoke(SHIP, {"op": "escrow-release", "key": OFFER})
            settled = concurrent_requests(lambda: a.advance(SHIP, BRANCH), lambda: b.advance(SHIP, BRANCH))
            self.assertCountEqual([result["op"] for result in settled], ["regraft", "done"])
            self.assertTrue(a.receive_witness(ticket)["duplicate"])
            ledger = b.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual(ledger["balances"], [[1, 7], [3, 5], [4, 0]])
            self.assertEqual((ledger["held"], ledger["total"]), (0, 12))
            target = b.invoke(SHIP, {"op": "target", "key": OFFER})
            self.assertEqual(target["version"], 1)
            self.assertEqual(target["escrow"]["proof"], target["witness_citations"][0]["event_sha256"])

    def test_regrant_cannot_redeem_an_old_quote_and_refund_replay_is_harmless(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            issue(mesh)
            ticket = mesh.send_witness(SHIP, BRANCH)
            self.assertEqual(mesh.receive_witness(ticket)["op"], "witness-filled")
            for op in ["revoke", "grant"]:
                mesh.invoke(SHIP, {"op": op, "branch": BRANCH, "key": OFFER})
            self.assertTrue(mesh.receive_witness(ticket)["duplicate"])
            self.assertEqual(mesh.advance(SHIP, BRANCH)["reason"], "revoked")
            for _ in range(2):
                mesh.invoke(SHIP, {"op": "escrow-release", "key": OFFER})
            self.assertIsNone(mesh.invoke(SHIP, {"op": "target", "key": OFFER}))
            ledger = mesh.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual((ledger["balances"], ledger["held"], ledger["total"]), (BALANCES, 0, 12))
            self.assertEqual(ledger["offers"][0]["status"], "refunded")

    def test_reply_landing_after_deadline_never_buys_a_plan(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            issue(mesh)
            ticket = mesh.send_witness(SHIP, BRANCH)
            mesh.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE + 1})
            # The reply is still a valid HOL theorem. It missed this owner's payment cutoff.
            self.assertEqual(mesh.receive_witness(ticket)["op"], "witness-filled")
            self.assertEqual(mesh.advance(SHIP, BRANCH)["reason"], "escrow-expired")
            mesh.invoke(SHIP, {"op": "escrow-release", "key": OFFER})
            self.assertIsNone(mesh.invoke(SHIP, {"op": "target", "key": OFFER}))
            before = mesh.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual((before["balances"], before["held"], before["total"]), (BALANCES, 0, 12))
            with self.assertRaises(ValueError):
                mesh.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE})
            self.assertEqual(mesh.invoke(SHIP, {"op": "escrow-ledger"}), before)

    def test_timely_quote_cannot_pay_for_a_changed_cut_whose_delta_arrives_late(self):
        with TemporaryDirectory() as directory, Mesh(members(directory)) as mesh:
            issue(mesh)
            join_cases(mesh, 40, [ANCHOR, WET])
            first = mesh.advance(SHIP, BRANCH)
            self.assertEqual(first["witness"], 17)
            join_cases(mesh, 41, [ANCHOR, WET, SHIFT])
            ticket = mesh.send_witness(SHIP, BRANCH)
            mesh.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE + 1})
            repaired = mesh.receive_witness(ticket)
            self.assertEqual((repaired["witness"], repaired["transport"]["residual"]), (17, [SHIFT]))
            self.assertNotEqual(repaired["event_sha256"], first["event_sha256"])
            self.assertEqual(mesh.advance(SHIP, BRANCH)["reason"], "escrow-expired")
            mesh.invoke(SHIP, {"op": "escrow-release", "key": OFFER})
            self.assertIsNone(mesh.invoke(SHIP, {"op": "target", "key": OFFER}))
            ledger = mesh.invoke(SHIP, {"op": "escrow-ledger"})
            self.assertEqual(ledger["balances"], BALANCES)


if __name__ == "__main__":
    unittest.main()
