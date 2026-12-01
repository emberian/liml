"""Reopen an issued conversion under changing facts and pinned remote replies."""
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


class ConversionJournalTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.members = {w: local_member(w, Path(tmp.name) / f"{w}.db") for w in (1, 2)}
        self.request = load(ROOT / "calculus/examples/grow-request.json")
        self.facts = self.request.pop("facts")
        self.request["select"] = {"old": 2}
        # Return the reply at the caller's port and key, after transporting it back.
        self.request["type"] = {"ground": [{"add": [{"lit": 2}, {"var": 3}]},
                                           {"add": [{"var": 4}, {"lit": 1}]}]}
        self.request["old"][0]["term"] = {"var": 0}
        # The archived request mentions 201. The producer will actually return 203.
        self.receiver_facts = [*self.facts, [2, 13, 202], [3, 13, 203]]
        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "growth-cut", "version": 0, "facts": self.facts})
            mesh.invoke(2, {"op": "growth-cut", "version": 0, "facts": self.receiver_facts})
            mesh.invoke(1, {"op": "start-conversion", "branch": 10, "count": 1, "request": self.request})

    def test_delayed_donation_and_real_reply_survive_restart_and_revocation(self):
        destination_warrant, actual_return = [1, 13, 101], [2, 13, 202]
        callback = {"case": 3, "clock": ["swap", "idle"], "term": {"var": 0}}
        offer = [13, 0, 1, 5, 100, 101]
        route = {"world": 1, "root": 61}
        options = {"select": {"fresh": 3}, "extension": {"fresh": [3], "seams": []},
                   "providers": [{"case": 3, "world": 1, "root": 60}], "reply_provider": route}
        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "publish-callbacks", "root": 60, "callbacks": [callback]})
            mesh.invoke(1, {"op": "publish-conversion-replies", "root": 61,
                            "replies": [{"offer": offer, "reply": 203}]})
            admission = mesh.carry_conversion(1, 10, 70, 2, 20, **options)
            self.assertEqual(admission["status"], "installed")
            donor_ticket = mesh.send_callback(2, 20)
            with self.assertRaises(ValueError):
                mesh.receive_conversion_reply(donor_ticket)
            mesh.invoke(2, {"op": "growth-cut", "version": 1,
                            "facts": [r for r in self.receiver_facts if r != destination_warrant]})
        with Mesh(self.members) as mesh:
            first = mesh.receive_callback(donor_ticket)
            self.assertEqual(first["status"], "missing-facts")
            self.assertIn(destination_warrant, first["missing_facts"])
            mesh.invoke(2, {"op": "growth-cut", "version": 2, "facts": self.receiver_facts})
            ticket = mesh.send_conversion_reply(2, 20)
            mesh.invoke(2, {"op": "growth-cut", "version": 3,
                            "facts": [r for r in self.receiver_facts if r != actual_return]})
        with Mesh(self.members) as mesh:
            pending = mesh.receive_conversion_reply(ticket)
            self.assertEqual(pending["status"], "missing-facts")
            self.assertIn(actual_return, pending["missing_facts"])
            self.assertEqual(mesh.receive_conversion_reply(ticket), dict(pending, duplicate=True))
            self.assertEqual(mesh.receive_callback(donor_ticket), dict(first, duplicate=True))
            self.assertEqual(mesh.carry_conversion(1, 10, 70, 2, 20, **options), dict(admission, duplicate=True))
            self.assertIsNone(mesh.invoke(2, {"op": "output", "branch": 20}))
            mesh.invoke(2, {"op": "growth-cut", "version": 4, "facts": self.receiver_facts})

        rendezvous = Barrier(2)

        def resume(_):
            with Mesh({2: self.members[2]}) as receiver:
                rendezvous.wait(timeout=15)
                return receiver.advance(2, 20)

        with ThreadPoolExecutor(2) as pool:
            outcomes = list(pool.map(resume, range(2)))
        for result in outcomes:
            self.assertEqual((result["status"], result["clock_code"], result["value"],
                              result["source_reply"], result["reply"]), ("returned", 5, 202, 202, 203))
        self.assertEqual(sorted(r["duplicate"] for r in outcomes), [False, True])
        with Mesh({2: self.members[2]}) as receiver:
            state = receiver.invoke(2, {"op": "inspect", "branch": 20})
            self.assertEqual(state["answer"]["question"]["offer"], offer)
            self.assertEqual(state["answer"]["reply"], 203)
            self.assertEqual(sum(e["op"] == "conversion-return" for e in state["events"]), 1)

    def test_inherited_selection_explicit_plan_and_immutable_offer_address(self):
        # The old callback on its single swap emits code 3. Same endpoints,
        # warrant and query on another clock are a different offer.
        reply_pin = {"world": 1, "root": 62}
        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "publish-conversion-replies", "root": 62, "replies": [
                {"offer": [13, 0, 1, 5, 100, 101], "reply": 203}]})
            mesh.carry_conversion(1, 10, 71, 2, 21, reply_provider=reply_pin)
            step = mesh.invoke(2, {"op": "tick", "branch": 21})
            self.assertEqual((step["op"], step["question"]["offer"]), ("ask-flight", [13, 0, 1, 3, 100, 101]))
            with self.assertRaisesRegex(ValueError, "no reply for this offer"):
                mesh.send_conversion_reply(2, 21)
            self.assertIsNone(mesh.invoke(2, {"op": "output", "branch": 21}))
            with self.assertRaises(ValueError):
                mesh.carry_conversion(1, 10, 71, 2, 21, select=None, reply_provider=reply_pin)
            mesh.carry_conversion(1, 10, 71, 2, 22, select=None)
            plan = mesh.advance(2, 22)
            self.assertEqual((plan["status"], plan["missing"]), ("awaiting", [7, 9]))
            with self.assertRaises(ValueError):
                mesh.receive_conversion_reply({"caller": 2, "branch": 21, "slot": 999, "world": 1})
            with self.assertRaises(ValueError):
                mesh.invoke(2, {"op": "route-conversion-reply", "branch": 21,
                                "provider": {"world": 1, "root": 63}})
            for op in ("install-conversion", "deliver-flight"):
                with self.assertRaises(ValueError):
                    mesh.invoke(2, {"op": op, "branch": 22, "archive": {"root": 71}})

    def test_agreement_at_zero_can_be_carried_but_cannot_issue_a_failed_basis_check(self):
        # x + 1 and 1 agree at zero. The second coordinate distinguishes them.
        request = dict(self.request, key=dict(self.request["key"], to={"lit": 1}))
        with Mesh(self.members) as mesh:
            capture = {"op": "start-conversion", "request": request}
            failed = mesh.invoke(1, dict(capture, branch=14, count=2))
            self.assertEqual(failed["status"], "refused")
            with self.assertRaises(ValueError):
                mesh.carry_conversion(1, 14, 72, 2, 24)
            actual = mesh.invoke(1, dict(capture, branch=13, count=1))
            self.assertEqual((actual["status"], actual["checked"]), ("captured", [1]))
            mesh.carry_conversion(1, 13, 72, 2, 24)
            origin = mesh.invoke(2, {"op": "conversion-origin", "branch": 24})
            self.assertEqual(origin["frame"], actual["frame"])
            check = mesh.advance(2, 24)
            self.assertEqual(check["status"], "refused")
            state = mesh.invoke(2, {"op": "inspect", "branch": 24})
            self.assertEqual((state["issued"], state["answer"], state["completed"]), (None, None, None))


if __name__ == "__main__":
    unittest.main()
