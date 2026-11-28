"""Durable delivery of selected callback code through the compiled growth judgment."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from calculus.check import check, load
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


class CallbackJournalTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.owner = Path(tmp.name) / "owner.sqlite"
        self.donor = Path(tmp.name) / "donor.sqlite"
        self.members = {1: local_member(1, self.owner), 2: local_member(2, self.donor)}
        self.request = load(ROOT / "calculus/examples/grow-request.json")
        self.facts = self.request.pop("facts")
        self.route = {"case": 7, "world": 2, "root": 44}
        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "growth-cut", "version": 0, "facts": self.facts})
            mesh.invoke(1, {"op": "archive-growth", "request": dict(self.request, select={"fresh": 7}),
                            "branch": 10})

    def publish(self, mesh, term):
        mesh.invoke(2, {"op": "publish-callbacks", "root": 44,
                        "callbacks": [{"case": 7, "term": term, "clock": ["swap"]}]})
        mesh.invoke(1, {"op": "route-callback", "branch": 10, "provider": self.route})

    def test_concurrent_delivery_commits_once_and_child_rechecks(self):
        with Mesh(self.members) as mesh:
            waiting = mesh.advance(1, 10)
            self.assertEqual((waiting["status"], waiting["unrouted"]), ("awaiting", 7))
            self.publish(mesh, {"var": 2})
            registration = {"op": "archive-growth", "request": dict(self.request, select={"fresh": 7}),
                            "branch": 10}
            self.assertTrue(mesh.invoke(1, registration))
            with self.assertRaisesRegex(ValueError, "branch id in use"):
                mesh.invoke(1, dict(registration, providers=[self.route]))
            ticket = mesh.send_callback(1, 10)
        barrier = Barrier(2)

        def finish(_):
            with Mesh(self.members) as mesh:
                barrier.wait(timeout=15)
                return mesh.receive_callback(ticket)

        with ThreadPoolExecutor(2) as executor:
            results = list(executor.map(finish, range(2)))
        self.assertEqual([result["value"] for result in results], [3, 3])
        self.assertEqual(sorted(result["duplicate"] for result in results), [False, True])
        with Mesh(self.members) as mesh:
            state = mesh.invoke(1, {"op": "inspect", "branch": 10})
            self.assertEqual(sum(e["op"] == "growth-return" for e in state["events"]), 1)
            mesh.invoke(1, {"op": "fork", "branch": 10, "child": 11})
            mesh.invoke(1, {"op": "growth-cut", "version": 1, "facts": []})
            self.assertEqual(mesh.advance(1, 11)["status"], "refused")
            version = mesh.receive_callback(ticket)["cut_version"]
            self.assertEqual(mesh.invoke(1, {"op": "growth-cut", "version": version})["facts"], self.facts)
            mesh.invoke(1, {"op": "growth-cut", "version": 2, "facts": self.facts})
            self.assertEqual(mesh.advance(1, 11)["cut_version"], 3)
            child = mesh.invoke(1, {"op": "inspect", "branch": 11})
            self.assertFalse(any(e["op"] == "ask-callback" for e in child["events"]))

    def test_producer_intent_and_owner_delivery_bind_exact_code(self):
        with Mesh(self.members) as mesh:
            self.publish(mesh, {"lit": 99})
            ticket = mesh.send_callback(1, 10)
            outcome = mesh.receive_callback(ticket)
            self.assertEqual((outcome["status"], outcome["seam"]), ("conflict", [2, 7]))
            with self.assertRaisesRegex(ValueError, "immutable"):
                mesh.invoke(2, {"op": "publish-callbacks", "root": 44, "callbacks": []})
        kernel = NativeKernel()
        with closing(Store(self.donor, 2, kernel)) as producer:
            reply = producer.turn({"op": "recall-callback", "caller": 1, "branch": 10, "slot": 0})
            with self.assertRaisesRegex(ValueError, "another question"):
                producer.turn({"op": "answer-callback", "question": dict(reply["question"], case=9)})
        with closing(Store(self.owner, 1, kernel)) as owner:
            changed = dict(reply, callback=dict(reply["callback"], term={"var": 2}))
            with self.assertRaisesRegex(ValueError, "different reply"):
                owner.turn({"op": "deliver-callback", "branch": 10, "reply": changed})
            self.assertIsNone(owner.turn({"op": "output", "branch": 10}))

    def test_fork_replaces_only_the_donor_in_a_current_seam_conflict(self):
        extra_fact = [99, 5, 6]
        facts = [*self.facts, extra_fact]
        wrong = {"case": 7, "clock": ["swap"], "term": {"let": [{"known": extra_fact}, {"lit": 3}]}}
        right = {"case": 7, "clock": ["swap"], "term": {"add": [{"var": 2}, {"lit": 0}]}}
        independent = {"case": 9, "clock": [], "term": {"lit": 90}}
        source = dict(self.request, fresh=[9, 7], schedule="exchange")
        routes = [dict(self.route, case=9), self.route]
        repair = {"op": "fork", "branch": 21, "child": 22, "replace-callback": dict(self.route, root=45)}
        # Both observers return 3 on this clock. Only comparison of their
        # open callbacks can distinguish them on the seam.
        unglued = dict(source, seams=[], donors=[wrong], facts=facts)
        for selected in ({"old": 2}, {"fresh": 7}):
            observed = check(dict(unglued, select=selected))
            self.assertEqual((observed["clock_code"], observed["value"]), (3, 3))

        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "growth-cut", "version": 1, "facts": facts})
            mesh.invoke(2, {"op": "publish-callbacks", "root": 44, "callbacks": [independent, wrong]})
            mesh.invoke(2, {"op": "publish-callbacks", "root": 45, "callbacks": [right]})
            mesh.invoke(1, {"op": "archive-growth", "branch": 20, "request": source, "providers": routes})
            after_nine = mesh.advance(1, 20)
            self.assertEqual(after_nine["missing"], [7])
            mesh.invoke(1, {"op": "fork", "branch": 20, "child": 21, "select": {"fresh": 7}})
            original = mesh.send_callback(1, 21)
            conflict = mesh.receive_callback(original)
            self.assertEqual((conflict["status"], conflict["seam"]), ("conflict", [2, 7]))
            with self.assertRaises(ValueError):
                mesh.invoke(1, dict(repair, **{"replace-callback": dict(self.route, case=9, root=45)}))
            # Removing this premise makes the donated term ill-typed. The
            # recorded conflict alone cannot authorize present-day surgery.
            mesh.invoke(1, {"op": "growth-cut", "version": 2, "facts": self.facts})
            self.assertEqual(mesh.advance(1, 21)["status"], "refused")
            with self.assertRaises(ValueError):
                mesh.invoke(1, repair)
            mesh.invoke(1, {"op": "growth-cut", "version": 3, "facts": facts})
            mesh.invoke(1, repair)
            replacement = mesh.send_callback(1, 22)
            self.assertEqual((original["branch"], replacement["branch"]), (21, 22))

        with Mesh(self.members) as mesh:
            returned = mesh.receive_callback(replacement)
            self.assertEqual((returned["status"], returned["clock_code"], returned["value"]), ("returned", 3, 3))
            self.assertTrue(mesh.invoke(1, repair))
            with self.assertRaises(ValueError):
                mesh.invoke(1, dict(repair, branch=22, child=23))
            self.assertEqual(mesh.receive_callback(original), dict(conflict, duplicate=True))
            self.assertEqual(mesh.receive_callback(replacement), dict(returned, duplicate=True))
            parent = mesh.invoke(1, {"op": "inspect", "branch": 21})
            child = mesh.invoke(1, {"op": "inspect", "branch": 22})
            self.assertEqual(child["request"], parent["request"])
            self.assertEqual(child["events"][0]["repair"], {
                "from": self.route, "to": repair["replace-callback"], "seam": [2, 7], "cut_version": 4,
            })
            self.assertEqual(parent["callbacks"], [independent, wrong])
            self.assertEqual(child["callbacks"], [independent, right])
            questions = [event["question"] for event in child["events"] if event["op"] == "ask-callback"]
            self.assertEqual([(q["case"], q["root"]) for q in questions], [(7, 45)])
            self.assertEqual(sum(e["op"] == "growth-return" for e in child["events"]), 1)

    def test_source_authored_inheritance_cannot_be_replaced_at_a_donor(self):
        other_old = {"case": 3, "clock": ["swap"], "term": {"lit": 3}}
        source = dict(self.request, old=[*self.request["old"], other_old], select={"fresh": 7},
                      seams=[[2, 7], [3, 7]], inherit=[[2, 7]])
        with Mesh(self.members) as mesh:
            mesh.invoke(1, {"op": "archive-growth", "branch": 20, "request": source})
            conflict = mesh.advance(1, 20)
            self.assertEqual((conflict["status"], conflict["seam"]), ("conflict", [3, 7]))
            with self.assertRaises(ValueError):
                mesh.invoke(1, {"op": "fork", "branch": 20, "child": 21, "replace-callback": self.route})


if __name__ == "__main__":
    unittest.main()
