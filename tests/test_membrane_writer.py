import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier

from examples import membrane_writer as cargo
from runtime.mesh import Mesh


class MembraneWriterTests(unittest.TestCase):
    def test_reacquisition_fences_the_original_request_for_the_same_proposal(self):
        with TemporaryDirectory() as directory:
            result = cargo.run(Path(directory))
        self.assertEqual(result["writers"], [cargo.holder(cargo.BRIDGE, 0), cargo.holder(cargo.GANTRY, 1),
                                             cargo.holder(cargo.BRIDGE, 2)])
        self.assertEqual(result["recovered_transfer"], result["writers"][1])
        self.assertEqual((result["missing_writer"], result["copied_branch"], result["delayed_order"]),
                         ("writer-required", "writer", "stale-writer"))
        self.assertTrue(result["replay_after_revoke"])
        self.assertEqual(result["old_order_after_commit"], "already-committed")
        self.assertEqual((result["target"]["key"], result["target"]["version"], result["target"]["value"]),
                         (cargo.BAY, 1, cargo.TONNES))
        self.assertEqual(result["target"]["writer"], cargo.holder(cargo.BRIDGE, 2))

    def test_origin_requires_routed_delivery_and_its_current_grant(self):
        with TemporaryDirectory() as directory, Mesh(cargo.members(Path(directory), cargo.WORLDS)) as mesh:
            cargo.prepare(mesh)
            # Import the gantry candidate at the dock before it has a writer.
            self.assertEqual(cargo.settle(mesh, cargo.GANTRY, 0)["reason"], "writer")
            first = cargo.delegate(mesh, cargo.BRIDGE, cargo.GANTRY, 0)
            dock, owner, source = cargo.ORIGIN
            # The candidate is already genuine and stored. Knowing its address
            # and the current generation still cannot originate this delivery.
            direct = dict(op="accept-membrane-return", branch=owner, root=source,
                          candidate=dict(world=cargo.GANTRY[0], root=cargo.GANTRY[2]), generation=1)
            with self.assertRaisesRegex(ValueError, "route a membrane writer turn"):
                mesh.invoke(dock, direct)
            with self.assertRaisesRegex(ValueError, "route a membrane writer turn"):
                mesh.invoke(dock, dict(direct, delegate=dict(world=cargo.SPARE[0], branch=cargo.SPARE[1])))
            self.assertIsNone(mesh.invoke(dock, dict(op="target", key=cargo.BAY)))

            for op in ("revoke", "grant"):
                policy = mesh.invoke(dock, dict(op=op, branch=owner, key=cargo.BAY))
                refused = cargo.delegate(mesh, cargo.GANTRY, cargo.SPARE, 1)
                self.assertEqual((refused["status"], refused["reason"], refused["epoch"]),
                                 ("refused", "revoked", policy["epoch"]))
                self.assertEqual(cargo.settle(mesh, cargo.GANTRY, 1)["reason"], "revoked")
                self.assertIsNone(mesh.invoke(dock, dict(op="target", key=cargo.BAY)))
                self.assertEqual(cargo.delegate(mesh, cargo.BRIDGE, cargo.GANTRY, 0),
                                 dict(first, duplicate=True))

    def test_two_routers_cannot_move_one_generation_to_two_branches(self):
        with TemporaryDirectory() as directory:
            config = cargo.members(Path(directory), cargo.WORLDS)
            with Mesh(config) as left, Mesh(config) as right:
                cargo.prepare(left)
                start = Barrier(2)

                def move(mesh, target):
                    start.wait(timeout=30)
                    return target, cargo.delegate(mesh, cargo.BRIDGE, target, 0)

                with ThreadPoolExecutor(max_workers=2) as pool:
                    futures = [pool.submit(move, m, t) for m, t in ((left, cargo.GANTRY), (right, cargo.SPARE))]
                    replies = [future.result() for future in futures]
                self.assertCountEqual([r["status"] for _, r in replies], ["delegated", "refused"])
                winner, transfer = next((t, r) for t, r in replies if r["status"] == "delegated")
                loser, denied = next((t, r) for t, r in replies if r["status"] == "refused")
                self.assertEqual(transfer["writer"], cargo.holder(winner, 1))
                self.assertFalse(transfer["duplicate"])
                self.assertEqual(denied["reason"], "stale-writer")
                self.assertEqual(cargo.settle(right, loser, 1)["reason"], "writer")
                committed = cargo.settle(left, winner, 1)
                self.assertEqual((committed["status"], committed["target"]["version"]), ("committed", 1))


if __name__ == "__main__":
    unittest.main()
