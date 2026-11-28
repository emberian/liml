"""A coordinate child and its source flight settle independently across vat restarts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.coordinate_vats import (
    BAND, BAND_ROOT, CALIBRATED, CALIBRATION_ROOT, CALIBRATOR, CHILD, FLIGHT_ROOT,
    ORIGIN, OWNER, PARENT, child_request, park, receive_after_restart,
)
from examples.capsule_handoff import members
from runtime.mesh import Mesh


class CoordinateJournal(unittest.TestCase):
    def test_competing_returns_keep_instrument_and_original_flight_pins(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            parked = park(directory)
            first, second = parked["tickets"]
            with Mesh(members(directory, (ORIGIN, OWNER, CALIBRATOR))) as mesh:
                registered = mesh.invoke(OWNER, child_request())
                self.assertTrue(registered["duplicate"])
                with self.assertRaises(ValueError):
                    mesh.invoke(OWNER, dict(child_request(), scope=32))
                with self.assertRaises(ValueError):
                    mesh.invoke(ORIGIN, {"op": "publish-measurement", "root": BAND_ROOT,
                                         "frame": registered["frame"], "channel": BAND, "value": 48})
                with self.assertRaises(ValueError):
                    mesh.receive_measurement(dict(second, world=ORIGIN))
                with self.assertRaises(ValueError):
                    mesh.invoke(OWNER, {"op": "deliver-measurement", "branch": CHILD, "reply": {}})
                self.assertEqual(mesh.receive_measurement(first)["status"], "ambiguous")
            receive_after_restart(directory, parked)

            # Separate transports and SQLite connections resume the same
            # admitted child at the restored cut without either instrument.
            barrier = Barrier(2)

            def settle():
                with Mesh(members(directory, (OWNER,))) as mesh:
                    barrier.wait(timeout=15)
                    return mesh.advance(OWNER, CHILD)

            with ThreadPoolExecutor(2) as pool:
                futures = [pool.submit(settle) for _ in range(2)]
                outcomes = [future.result() for future in futures]
            self.assertEqual(sorted(r["duplicate"] for r in outcomes), [False, True])
            for r in outcomes:
                self.assertEqual((r["status"], r["reply"], r["source_reply"], r["value"]),
                                 ("returned", 201, 200, 200))
                self.assertEqual(r["source"]["flight"], parked["pending_parent"]["question"])
                self.assertEqual(r["source"]["reply_provider"], {"world": ORIGIN, "root": FLIGHT_ROOT})
                self.assertEqual([(m["world"], m["root"], m["channel"], m["value"]) for m in r["reports"]],
                                 [(ORIGIN, BAND_ROOT, BAND, 47), (CALIBRATOR, CALIBRATION_ROOT, CALIBRATED, 82)])

            with Mesh(members(directory, (ORIGIN, OWNER))) as mesh:
                self.assertEqual(mesh.invoke(OWNER, {"op": "inspect", "branch": PARENT})["pending"],
                                 parked["pending_parent"])
                with self.assertRaises(ValueError):
                    mesh.send_measurement(OWNER, CHILD)
                parent = mesh.receive_conversion_reply(parked["flight"])
                self.assertEqual((parent["status"], parent["reply"], parent["value"]), ("returned", 203, 202))
                with self.assertRaises(ValueError):
                    mesh.invoke(OWNER, dict(child_request(), branch=CHILD + 1))
                events = mesh.invoke(OWNER, {"op": "inspect", "branch": CHILD})["events"]
                self.assertEqual(sum(e["op"] == "measurement-recorded" for e in events), 2)
                self.assertEqual(sum(e["op"] == "coordinate-return" for e in events), 1)


if __name__ == "__main__":
    unittest.main()
