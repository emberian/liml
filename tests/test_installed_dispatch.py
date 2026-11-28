"""End-to-end package delivery using both translated CakeML workers."""
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples import installed_dispatch


class InstalledDispatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with CheckedRouting() as routing, CheckedResidentMachine() as resident:
            cls.trip = installed_dispatch.run(routing, resident.exchange)

    def test_menu_mismatch_failed_replay_and_deferral_leave_day_service_live(self):
        self.assertEqual(self.trip["day"], {
            "wrong_menu": "incompatible", "failure": "replay-refused",
            "after_failure": "Sleeper arriving", "deferral": "deferred",
            "after_deferral": "Day ferry boarding", "retry_after_trip": "stale",
            "still_active": True, "passenger_replies": 2,
        })

    def test_advanced_private_wire_changes_passenger_service(self):
        self.assertEqual(self.trip["yard"], {"entry": 0, "saved": 3, "offer": 81, "departures": 1})
        self.assertEqual(self.trip["installed"], "installed")
        self.assertTrue(self.trip["replayed_history"])
        self.assertTrue(self.trip["same_rail_descriptor"])
        self.assertTrue(self.trip["distinct_rail_tickets"])
        self.assertTrue(self.trip["retired_reply_refused"])
        self.assertEqual(self.trip["board"], "Night ferry boarding")
        self.assertEqual(self.trip["late_board"], ["Sleeper arriving", "Night ferry boarding"])

    def test_receiving_fork_rejects_other_station_packet_lease_and_passenger_reply(self):
        self.assertEqual(self.trip["fork"], {
            "old_packet": "stale", "old_lease": "denied", "kept_day_desk": True,
            "installed": "installed", "foreign_reply_refused": True, "board": "Night ferry boarding",
        })


if __name__ == "__main__":
    unittest.main()
