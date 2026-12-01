"""An in-flight observation belongs to its issuing branch and binding."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import membrane_interaction as ui, membrane_vats as vats
from runtime.mesh import Mesh


class InFlightChannels(unittest.TestCase):
    def test_one_branch_rebinds_while_its_sibling_receives_the_older_generation(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            frozen = vats.prepare(directory)
            peers = vats.members(directory, (vats.SCREEN, vats.OWNER, vats.LAB))
            with Mesh(peers) as mesh:
                mesh.poll_membrane(vats.SCREEN, vats.BRANCH, 1)
                vats.bind_lens(mesh)
                first = mesh.poll_membrane(vats.SCREEN, vats.BRANCH, 2)
                self.assertEqual(first["value"], 90)
                mesh.carry_membrane(vats.SCREEN, vats.BRANCH, 250, vats.OWNER, vats.COPY)
                vats.publish(mesh, vats.LENS, 1, vats.LENS_SECOND, [[vats.LENS_METHOD, 40, 93]])
                old = mesh.send_membrane(vats.SCREEN, vats.BRANCH, 2)
                kept = mesh.send_membrane(vats.OWNER, vats.COPY, 2)
                for ticket in (old, kept):
                    self.assertEqual((ticket["status"], ticket["generation"], ticket["index"]), ("issued", 2, 2))
                self.assertNotEqual(old["question"], kept["question"])
                self.assertEqual(vats.view(mesh), first)
                vats.publish(mesh, vats.LENS, 2, vats.LENS_EMPTY, [])

            # The producer has advanced and all processes have restarted. The
            # screen removes the lens before its already-issued answer arrives.
            with Mesh(peers) as mesh:
                net = ui.screen()
                projector = ui.attach(net, mesh, vats.SCREEN, vats.BRANCH)
                self.assertEqual(ui.draw(net, projector, 3), [{"view": "panel", "value": "Lens reading 90"}])
                mesh.invoke(vats.SCREEN, {"op": "edit-membrane", "branch": vats.BRANCH,
                            "revision": first["revision"], "index": 2, "binding": {"hole": "another-lens"}})
                edited = vats.view(mesh)
                self.assertEqual(edited["observations"], [frozen, first["observations"][1], None])
                self.assertEqual(ui.draw(net, projector, 2), [{"view": "panel", "value": None}])
                with self.assertRaisesRegex(ValueError, "previous membrane binding"):
                    mesh.receive_membrane(old)
                self.assertEqual(vats.view(mesh), edited)
                self.assertEqual(ui.draw(net, projector, 0), [])

                # Publishing generation 3 did not issue it to this subscriber.
                with self.assertRaisesRegex(ValueError, "issuing vat's record"):
                    mesh.receive_membrane(dict(kept, generation=3))
                self.assertEqual(vats.view(mesh, vats.COPY, vats.OWNER)["value"], 90)
                admitted = mesh.receive_membrane(kept)
                self.assertEqual((admitted["status"], admitted["value"]), ("ready", 93))
                row = admitted["observations"][2]
                self.assertEqual(row, [vats.OWNER, vats.COPY, kept["ticket"], vats.LAB,
                                       vats.LENS_SECOND, vats.LENS_METHOD, 40, 93])
                retry = mesh.receive_membrane(kept)
                self.assertEqual((retry["revision"], retry["duplicate"]), (admitted["revision"], True))
                deletion = mesh.send_membrane(vats.OWNER, vats.COPY, 2)
                self.assertEqual((deletion["status"], deletion["generation"]), ("issued", 3))
                absent = mesh.receive_membrane(deletion)
                self.assertEqual((absent["status"], absent["observations"][2]), ("absent", None))
                self.assertEqual(absent["revision"], admitted["revision"] + 1)
                idle = mesh.poll_membrane(vats.OWNER, vats.COPY, 2)
                self.assertEqual((idle["revision"], idle["caught_up"]), (absent["revision"], True))
                with self.assertRaisesRegex(ValueError, "no new issued generation"):
                    mesh.receive_membrane(mesh.send_membrane(vats.OWNER, vats.COPY, 2))


if __name__ == "__main__":
    unittest.main()
