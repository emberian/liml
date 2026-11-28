"""A portable reply must recheck both its original flight and a previously consumed field."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from calculus.check import load
from runtime.mesh import Mesh, local_member


class TypedFieldJournal(unittest.TestCase):
    def test_reopen_revoked_prefix_and_settle_once_without_source(self):
        ground = {"ground": [{"lit": 8}, {"lit": 42}]}
        schema = {"read": {"type": ground, "then": {"read": {"type": "Nat", "then": {
            "return": {"type": ground, "term": {"var": 1}}}}}}}
        request = load(ROOT / "calculus/examples/grow-request.json")
        initial = request.pop("facts")
        request.update(select={"old": 2}, fresh=[], seams=[], reply=999)
        actual = [[2, 13, 202], [3, 13, 203]]
        witness = [8, 42, 71]
        offer = [13, 0, 1, 3, 100, 101]
        with TemporaryDirectory() as tmp:
            members = {w: local_member(w, Path(tmp) / f"{w}.db") for w in (1, 2)}
            with Mesh(members) as mesh:
                mesh.invoke(1, dict(op="growth-cut", version=0, facts=initial))
                mesh.invoke(2, dict(op="growth-cut", version=0, facts=initial + actual + [witness]))
                mesh.invoke(1, dict(op="start-conversion", branch=10, count=1, request=request))
                mesh.invoke(1, dict(op="publish-conversion-replies", root=90, replies=[dict(offer=offer, reply=203)]))
                mesh.carry_conversion(1, 10, 80, 2, 11, reply_provider=dict(world=1, root=90))
                flight = mesh.advance(2, 11)
                self.assertEqual((flight["status"], flight["reply"]), ("returned", 203))
                start = dict(op="start-fields", branch=12, conversion=11, schema=schema)
                opened = mesh.invoke(2, start)
                self.assertEqual((opened["address"], opened["received_fields"]), (["ground", 8, 42], []))
                self.assertTrue(mesh.invoke(2, start)["duplicate"])
                mesh.invoke(2, dict(op="start-capsule", branch=21, program=[
                    {"return": {"bias": 71, "reply": 0, "clock": 0}}]))
                self.assertEqual(mesh.advance(2, 21)["value"], 71)
                supply_witness = dict(op="supply-field", branch=12, revision=0, from_capsule=21)
                mesh.invoke(2, dict(op="growth-cut", version=1, facts=initial + actual))
                self.assertEqual(mesh.invoke(2, supply_witness)["missing_facts"], [witness])
                mesh.invoke(2, dict(op="growth-cut", version=2, facts=initial + actual + [witness]))
                consumed = mesh.invoke(2, supply_witness)
                self.assertTrue(mesh.invoke(2, supply_witness)["duplicate"])
                with self.assertRaisesRegex(ValueError, "revision"):
                    mesh.invoke(2, dict(op="supply-field", branch=12, revision=0, value=71))
                self.assertEqual((consumed["received_fields"], consumed["address"]), ([71], ["nat"]))
                install = mesh.carry_fields(2, 12, 81, 1, 13)
                self.assertEqual(install["revision"], 1)
                self.assertEqual(install["decision"]["status"], "conversion-blocked")
                self.assertEqual(install["decision"]["cause"]["missing_facts"], actual)
                self.assertTrue(mesh.carry_fields(2, 12, 81, 1, 13)["duplicate"])

            dest = {1: members[1]}
            supply = dict(op="supply-field", branch=13, revision=1, value=99)
            with Mesh(dest) as solo:
                solo.invoke(1, dict(op="growth-cut", version=1, facts=initial + actual))
                for response in (solo.advance(1, 13), solo.invoke(1, supply)):
                    self.assertEqual((response["status"], response["missing_facts"], response["revision"]),
                                     ("missing-facts", [witness], 1))
                solo.invoke(1, dict(op="growth-cut", version=2, facts=initial + actual + [witness]))

            barrier = Barrier(2)

            def settle():
                with Mesh(dest) as solo:
                    barrier.wait()
                    return solo.invoke(1, supply)

            with ThreadPoolExecutor(2) as pool:
                a, b = [f.result() for f in (pool.submit(settle), pool.submit(settle))]
            self.assertNotEqual(a["duplicate"], b["duplicate"])
            self.assertEqual((a["status"], a["value"], a["received_fields"], a["revision"]),
                             ("returned", 71, [71, 99], 2))
            with Mesh(dest) as solo:
                with self.assertRaisesRegex(ValueError, "revision"):
                    solo.invoke(1, dict(supply, value=100))
                self.assertTrue(solo.advance(1, 13)["duplicate"])
                state = solo.invoke(1, dict(op="inspect", branch=13))
                self.assertEqual(state["base"]["answer"]["question"]["offer"], offer)
                self.assertEqual(state["base"]["answer"]["reply"], 203)
                origin, = state["input_runs"]
                self.assertEqual((origin["index"], origin["run"]["world"], origin["run"]["branch"]), (0, 2, 21))
                self.assertEqual(origin["run"]["terminal"], {"status": "value", "value": 71})
                self.assertEqual(sum(row["op"] == "fields-return" for row in state["events"]), 1)


if __name__ == "__main__":
    unittest.main()
