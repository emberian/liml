"""Adjudication checks every active use of one Ground triple at the receiving cut."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from examples.scoped_family import FAMILY, WEST_FACT, policy, set_cut, step, survey_return
from runtime.mesh import Mesh, local_member


class ScopedGroundDelivery(unittest.TestCase):
    def test_a_donor_cannot_pay_only_the_easy_use_of_a_repeated_ground(self):
        with TemporaryDirectory() as directory:
            owner, donor, branch = 4, 9, 1
            members = {w: local_member(w, Path(directory) / f"{w}.db") for w in (owner, donor)}
            with Mesh(members) as mesh:
                old = survey_return(mesh, owner, branch, 0, policy())
                provider = {"world": donor, "root": 17}
                def rules(cases):
                    return dict(policy(), proof_rules=[{"ground": WEST_FACT[:2], "provider": provider,
                                                       "cases": cases}])
                older = rules([[41, [88]]])
                at = set_cut(mesh, owner, branch, old, policy(), older)
                repeated = [*FAMILY[:2], 1, [*FAMILY[3], [42, *FAMILY[3][0][1:]]]]
                grew = step(mesh, owner, branch, at, edition=repeated)
                self.assertEqual(grew["event"]["missing"], [WEST_FACT])
                with self.assertRaisesRegex(ValueError, "cover every use"):
                    mesh.send_scoped_ground(owner, branch, grew["ticket"], WEST_FACT)
                cut = set_cut(mesh, owner, branch, grew, policy(), rules([[42, [1]], [41, [88]]]))
                with self.assertRaisesRegex(ValueError, "did not demand"):
                    mesh.send_scoped_ground(owner, branch, cut["ticket"], [31, 8, 89])
                mesh.invoke(donor, {"op": "publish-witnesses", "root": 17, "candidates": [88, 1]})
                ticket = mesh.send_scoped_ground(owner, branch, cut["ticket"], WEST_FACT)
                denied = mesh.receive_scoped_ground(ticket)
                self.assertEqual(denied["status"], "ground-unavailable")
                self.assertEqual(denied["claim"]["cases"], [[41, [88]], [42, [1]]])
                self.assertIsNone(denied["event_sha256"])
                self.assertEqual(denied["ticket"], cut["ticket"])
                self.assertEqual(mesh.receive_scoped_ground(ticket), dict(denied, duplicate=True))
                waiting = step(mesh, owner, branch, denied)
                self.assertEqual(waiting["event"]["missing"], [WEST_FACT])
