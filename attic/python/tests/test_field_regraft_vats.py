"""A regrafted prefix keeps its producing run when the child changes custodian."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import field_handoff, field_regraft_vats as regraft
from examples.capsule_handoff import members
from runtime.mesh import Mesh


class FieldRegraftVats(unittest.TestCase):
    def test_sealed_source_remains_available_and_mapped_child_can_travel(self):
        issuer, owner = regraft.ISSUER, regraft.OWNER
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            capture = regraft.park(directory)
            self.assertEqual((capture["source"]["reply"], capture["target"]["reply"]), (203, 202))
            self.assertEqual(capture["source"]["source_reply"], capture["target"]["source_reply"])

            with Mesh(members(directory, (owner, issuer))) as mesh:
                request = regraft.regraft_request()
                self.assertTrue(mesh.invoke(owner, request)["duplicate"])
                with self.assertRaises(ValueError):
                    mesh.invoke(owner, dict(request, program={"const": 74}))
                copied = mesh.carry_fields(owner, regraft.CHILD, 94, issuer, 37)
                self.assertEqual(copied["revision"], 2)
                self.assertEqual(copied["decision"]["missing_facts"], [regraft.GROUND_READING])

            with Mesh(members(directory, (issuer,))) as mesh:
                regraft.replace_facts(mesh, issuer, grant=[regraft.GROUND_READING, regraft.GROUND_CONFIRMATION])
                returned = field_handoff.field(mesh, issuer, 37, 2, 99)
                self.assertEqual((returned["received_fields"], returned["value"]), ([74, 81, 99], 99))
                state = mesh.invoke(issuer, {"op": "inspect", "branch": 37})
                source = state["regraft"]["source"]
                self.assertEqual((source["world"], source["branch"], source["root"], source["revision"]),
                                 (owner, regraft.PARENT, regraft.FIELDS_ROOT, 1))
                origin, = source["input_runs"]
                self.assertEqual((origin["index"], origin["run"]["prefix"]), (0, [field_handoff.OBSERVATION]))
                born, = state["input_runs"]
                self.assertEqual((born["index"], born["run"]["prefix"]), (1, [regraft.OFFSET_SAMPLE]))

            # The first owner's current cut is independent of the imported copy.
            resumed = regraft.resume(directory)
            self.assertEqual(resumed["revoked"], [regraft.GROUND_READING])
            new_branch = dict(regraft.regraft_request(), branch=38)
            starting = Barrier(2)

            def fork():
                with Mesh(members(directory, (owner,))) as router:
                    starting.wait()
                    return router.invoke(owner, new_branch)

            with ThreadPoolExecutor(2) as pool:
                attempts = [pool.submit(fork) for _ in range(2)]
                admissions = [attempt.result() for attempt in attempts]
            self.assertCountEqual([r["duplicate"] for r in admissions], [False, True])
            for admission in admissions:
                self.assertEqual((admission["received_fields"], admission["address"]), ([74], ["nat"]))
            with Mesh(members(directory, (owner,))) as mesh:
                events = mesh.invoke(owner, {"op": "inspect", "branch": 38})["events"]
                self.assertEqual(sum(event["op"] == "regraft-fields" for event in events), 1)
                undefined = mesh.invoke(owner, dict(new_branch, branch=39, program="fail"))
                self.assertEqual(undefined["status"], "transport-blocked")
                with self.assertRaises(ValueError):
                    mesh.invoke(owner, dict(new_branch, branch=40, source=dict(new_branch["source"], revision=0)))


if __name__ == "__main__":
    unittest.main()
