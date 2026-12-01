"""Observe forked coordinate residents at the receiving vat's current cut."""
from functools import partial
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.capsule_handoff import members
from examples.coordinate_vats import (
    BAND, CALIBRATOR, CHILD, DST_WARRANT, FLIGHT_FACTS, OWNER, PARENT,
    child_request, park, receive_after_restart,
)
from runtime.mesh import Mesh


class CoordinateObserver(unittest.TestCase):
    def test_attached_observers_reopen_on_recorded_slots_at_the_live_cut(self):
        candidate, response_tag = 110, 99
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            parked = park(directory)
            observe = {"op": "observe-coordinate", "branch": CHILD}
            attach = {"op": "attach-coordinate-observer", "branch": CHILD}
            listing = {"op": "coordinate-observers", "branch": CHILD}
            inspect = {"op": "inspect", "branch": CHILD}
            with Mesh(members(directory, (OWNER, CALIBRATOR))) as mesh:
                call = partial(mesh.invoke, OWNER)

                # The callback response is row zero. The old candidate follows it.
                publish = {"op": "publish-coordinate-observer", "root": candidate, "observer": {"field": [1, 0]}}
                self.assertTrue(call(publish))
                self.assertTrue(call(publish))
                with self.assertRaises(ValueError):
                    call(dict(publish, observer={"const": 0}))
                with self.assertRaises(ValueError):
                    call(dict(publish, root=response_tag, observer={"field": [0]}))
                call(dict(publish, root=response_tag, observer={"field": [0, 0]}))

                child = call(inspect)
                parent = call(dict(inspect, branch=PARENT))
                self.assertEqual(parent["pending"], parked["pending_parent"])
                self.assertEqual(call(listing), [])
                coarse = call(dict(observe, root=candidate))
                self.assertIsNone(coarse["attachment"])
                self.assertEqual(coarse["witnesses"], [{"candidate": 200, "value": 200},
                                                       {"candidate": 201, "value": 201}])
                self.assertEqual((coarse["status"], coarse["reports"]), ("conflict", child["reports"]))
                for slots in ([0, 0], [1]):  # Slot one is in flight, with no local receipt yet.
                    with self.assertRaises(ValueError):
                        call(dict(observe, root=candidate, slots=slots))
                self.assertEqual(call(inspect), child)

                bound = call(dict(attach, root=candidate))
                expected = dict(world=OWNER, branch=CHILD, root=candidate, coordinate_key=parked["modern"][0][1],
                                cut_version=3, sequence=child["events"][-1]["sequence"])
                self.assertEqual(bound, expected)
                tag_bound = call(dict(attach, root=response_tag))
                self.assertEqual(call(listing), [tag_bound, bound])
                self.assertEqual(call(dict(attach, root=candidate)), bound)

                mesh.receive_measurement(parked["tickets"][1])
                blocked = call(dict(observe, root=candidate))
                self.assertEqual((blocked["status"], blocked["missing_facts"]),
                                 ("missing-facts", [parked["modern"][1]]))
                self.assertEqual(blocked["attachment"], bound)

            receive_after_restart(directory, parked)
            with Mesh(members(directory, (OWNER,))) as mesh:
                call = partial(mesh.invoke, OWNER)

                child = call(inspect)
                self.assertEqual(call(listing), [tag_bound, bound])
                self.assertEqual(call(dict(attach, root=candidate)), bound)
                observed = call(dict(observe, root=candidate))
                self.assertEqual((observed["status"], observed["value"]), ("common", 201))
                self.assertEqual(observed["reports"], child["reports"])
                self.assertEqual([r["slot"] for r in observed["reports"]], [0, 1])
                self.assertEqual(observed["reports"][1]["run"]["terminal"]["value"], 82)
                self.assertEqual(observed, call(dict(observe, root=candidate, slots=[0, 1])))
                self.assertEqual(observed, call(dict(observe, root=candidate)))
                expected.update(op="observe-coordinate", source=child["source"], attachment=bound,
                                sequence=child["events"][-1]["sequence"], cut_version=5)
                self.assertEqual({k: observed[k] for k in expected}, expected)
                old = call(dict(observe, root=candidate, slots=[0]))
                self.assertEqual((old["status"], old["witnesses"], old["reports"]),
                                 ("conflict", coarse["witnesses"], child["reports"][:1]))

                # Modern reports still select candidate 201 when its historical
                # return loses the destination warrant. Only the response changes.
                tag = dict(observe, root=response_tag)
                original = call(tag)
                self.assertEqual((original["status"], original["value"]), ("common", 1))
                facts = [*FLIGHT_FACTS, *parked["modern"]]
                call({"op": "growth-cut", "version": 5, "facts": [f for f in facts if f != DST_WARRANT]})
                denied = call(tag)
                self.assertEqual((denied["status"], denied["value"], denied["cut_version"]), ("common", 6, 6))
                self.assertEqual(denied["attachment"], tag_bound)
                self.assertEqual(call(dict(observe, root=candidate))["value"], 201)
                call({"op": "growth-cut", "version": 6, "facts": facts})
                self.assertEqual(call(tag), dict(original, cut_version=7))
                self.assertEqual(call(inspect), child)
                self.assertEqual(call(dict(inspect, branch=PARENT)), parent)

    def test_attested_measurement_can_leave_an_empty_inverse_image(self):
        branch, instrument, observer = CHILD + 1, 115, 116
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            park(directory)
            with Mesh(members(directory, (OWNER,))) as mesh:
                call = partial(mesh.invoke, OWNER)

                call({"op": "publish-coordinate-observer", "root": observer, "observer": "fail"})
                observe = {"op": "observe-coordinate", "branch": CHILD, "root": observer}
                undefined = call(observe)
                self.assertEqual((undefined["status"], undefined["value"]), ("common", None))

                call({"op": "growth-cut", "version": 3, "facts": FLIGHT_FACTS})
                child = call(dict(child_request(), branch=branch, readouts=[{"name": BAND, "program": {"const": 47}}],
                                  instruments=[{"channel": BAND, "world": OWNER, "root": instrument}]))
                observe = dict(observe, branch=branch)
                self.assertEqual(call(observe)["status"], "refused")
                call({"op": "publish-measurement", "root": instrument, "frame": child["frame"],
                      "channel": BAND, "value": 48})
                measured = [4 + BAND, child["coordinate_key"], 48]
                call({"op": "growth-cut", "version": 4, "facts": [*FLIGHT_FACTS, measured]})
                mesh.receive_measurement(mesh.send_measurement(OWNER, branch))
                empty = call(observe)
                self.assertEqual((empty["status"], empty["candidates"]), ("empty-fiber", []))
                self.assertEqual([(r["root"], r["value"]) for r in empty["reports"]], [(instrument, 48)])
                prior = call(dict(observe, slots=[]))
                self.assertEqual((prior["status"], prior["reports"]), ("refused", []))


if __name__ == "__main__":
    unittest.main()
