"""Native dependent callbacks, independently authorized after a two-flight regraft."""
from contextlib import closing
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples import cargo_handoff as cargo
from runtime import json_words
from runtime.field_interaction import FieldInteraction
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


class CargoHandoff(unittest.TestCase):
    def test_each_dock_moves_its_own_field_and_callback_without_the_yard(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for dock, depot, pc, terminal in (("cold", 10, 1, 210), ("quarantine", 20, 2, 220)):
                with self.subTest(dock=dock):
                    yard = folder / "out" / dock
                    dep = cargo.capture(yard, dock)
                    self.assertEqual((dep["desk_pc"], dep["received_fields"]), (pc, [depot]))
                    self.assertEqual((dep["flight_replies"], dep["flight_clocks"]), ([203, 202], [3, 7]))
                    self.assertEqual((dep["before"], dep["after"]),
                                     (["ground", 13, depot], ["ground", 17, depot]))

                    # Only the parcel crosses the custody boundary. The native
                    # receiving process opens in another directory with a fresh
                    # vat. Both source workers were closed on return from capture.
                    incoming = folder / "in" / dock
                    incoming.mkdir(parents=True)
                    parcel = incoming / cargo.PARCEL
                    parcel.write_bytes((yard / cargo.PARCEL).read_bytes())
                    run = subprocess.run([sys.executable, str(cargo.ROOT / "examples/cargo_handoff.py"),
                                          "--resume", str(parcel), "--receiver", str(incoming)],
                                         cwd=incoming, capture_output=True, text=True, check=True)
                    arrived = json_words.loads(run.stdout)
                    self.assertEqual(arrived["unlicensed_history"], {"pc": 0, "offset": 0, "reason": 2})
                    self.assertEqual(arrived["other_branch_fields"], [depot, cargo.OLD_LOT])
                    self.assertEqual(arrived["unfunded_lot"], [[17, depot, cargo.NEW_LOT]])
                    self.assertEqual(arrived["donor_native_reply"], [6, 1, 17, depot, cargo.NEW_LOT])
                    self.assertEqual(arrived["revoked_prefix"], arrived["unfunded_lot"])
                    self.assertTrue(arrived["same_offer_after_donation"])
                    self.assertEqual(arrived["callback_address"], ["ground", depot, cargo.CUSTODY])
                    self.assertEqual(arrived["callback_tag"], depot)
                    self.assertEqual(arrived["terminal_label"], terminal)
                    self.assertEqual(arrived["wrong_callback"], "resident-refused")
                    self.assertEqual(arrived["accepted_fields"], [depot, cargo.NEW_LOT, cargo.RECEIPT_WITNESS])
                    self.assertEqual((arrived["committed_field_events"], arrived["settlements"]), (2, 1))
                    self.assertTrue(arrived["duplicate"])

    def test_receiving_dock_refuses_a_splice_of_two_individually_valid_captures(self):
        with TemporaryDirectory() as tmp, CheckedRouting() as admission, CheckedResidentMachine() as machine:
            folder = Path(tmp)
            cargo.capture(folder / "cold", "cold")
            cold = json_words.loads((folder / "cold" / cargo.PARCEL).read_bytes())
            other = cargo.dispatched(admission, machine.exchange, "quarantine")
            # The receiver licenses both dispatch instructions. A surviving
            # program and a surviving field also have to agree on the paid depot.
            packet = json_words.dumps(dict(cold, resident=other.words())).encode("utf-8")
            with closing(Store(folder / "receiver.sqlite", cargo.STATION, NativeKernel())) as store:
                pair = FieldInteraction(store, admission=admission, machine=machine.exchange, permit=lambda route: True)
                with self.assertRaisesRegex(Refused, "pairing denied"):
                    pair.install(cargo.INBOUND, packet, authorize=cargo.authorizes_cargo,
                                 allowed=cargo.receiving_rows())
                self.assertEqual(store.db.execute("SELECT count(*) FROM field_imports").fetchone()[0], 0)


if __name__ == "__main__":
    unittest.main()
