"""Transport serialized query programs between durable vats with the compiled worker."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


def ask(key, target):
    return {"ask": {"key": key, "cases": [], "default": target}}


def write(grant):
    return {"write": {"grant": grant, "bias": 0, "reply": 1, "clock": 1}}


def pin(key, world, root):
    return {"key": key, "world": world, "root": root}


def cut(mesh, world, version, facts=(), pins=(), grants=()):
    return mesh.invoke(world, dict(op="capsule-cut", version=version, facts=list(facts),
                                   pins=list(pins), grants=list(grants)))


class CapsuleJournalTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.members = {w: local_member(w, Path(tmp.name) / f"{w}.db") for w in (1, 2, 3)}

    def race(self, action):
        barrier = Barrier(2)

        def run(_):
            with Mesh(self.members) as mesh:
                barrier.wait(timeout=15)
                return action(mesh)

        with ThreadPoolExecutor(2) as pool:
            return list(pool.map(run, range(2)))

    def test_readmitted_method_edit_keeps_its_pending_read_after_layout_shrinks(self):
        past, future = [10, 7, 1], [20, 8, 0]
        host = [ask(90, 1), ask(91, 2), write(5)]
        methods = [{"name": 90, "body": [{"tail": 10}]}, {"name": 91, "body": [{"tail": 20}]}]
        old = {"host": host, "width": 4, "methods": methods}
        revised = dict(old, width=1)
        route = pin(20, 3, 50)
        with Mesh(self.members) as mesh:
            mesh.invoke(3, {"op": "publish-capsule-replies", "root": 50, "facts": [future]})
            cut(mesh, 1, 0, facts=[past])
            mesh.invoke(1, {"op": "start-capsule", "branch": 10, "program": old})
            parked = mesh.advance(1, 10)
            self.assertEqual((parked["status"], parked["pc"], parked["prefix"]), ("parked", 4, [past]))
            cut(mesh, 2, 0, pins=[route], grants=[5])
            for child in (11, 12):
                stale = mesh.carry_capsule(1, 10, 70, 2, child, program=revised)
                self.assertEqual((stale["status"], stale["offset"]), ("stale", 0))
            cut(mesh, 2, 1, facts=[past], pins=[route], grants=[5])
            tickets = [mesh.send_capsule_query(2, child) for child in (11, 12)]
            image = mesh.invoke(2, {"op": "inspect", "branch": 11})
            self.assertEqual((image["program"], image["pending"]["pc"]), (revised, 4))
        with Mesh(self.members) as mesh:
            # The first delivery finds the read parked. The second finds the
            # reply already available from its sibling at the same pin.
            for ticket in tickets:
                result = mesh.receive_capsule_query(ticket)
                self.assertEqual((result["status"], result.get("value"), result.get("prefix")),
                                 ("wrote", 13, [past, future]))
                self.assertEqual(mesh.receive_capsule_query(ticket), dict(result, duplicate=True))

    def test_advancing_a_parked_call_obeys_the_new_smaller_budget(self):
        a, b = [10, 7, 0], [20, 8, 1]
        with Mesh(self.members) as mesh:
            mesh.invoke(2, {"op": "publish-capsule-replies", "root": 50, "facts": [a]})
            cut(mesh, 1, 0, facts=[b], pins=[pin(10, 2, 50)], grants=[5])
            mesh.invoke(1, {"op": "start-capsule", "branch": 10,
                            "program": [ask(10, 1), ask(20, 2), write(5)]})
            pending = mesh.invoke(1, {"op": "tick", "branch": 10, "budget": 5})
            self.assertEqual(pending["op"], "ask-capsule")
        with Mesh(self.members) as mesh:
            paused = mesh.advance(1, 10, budget=1)
            self.assertEqual((paused["status"], paused["prefix"]), ("yield", [a]))
            self.assertEqual(mesh.invoke(1, {"op": "inspect", "branch": 10})["objects"], [])
            resumed = mesh.advance(1, 10, budget=1)
            self.assertEqual((resumed["status"], resumed["prefix"]), ("wrote", [a, b]))

    def test_chart_at_admission_travels_through_a_stale_custodian(self):
        chart = {"names": [[10, 110]], "read": [[10, [[70, 0, 7, 1]]]]}
        with Mesh(self.members) as mesh:
            mesh.invoke(1, dict(op="capsule-cut", version=0, facts=[[110, 70, 0]], grants=[], charts=[chart]))
            mesh.invoke(1, {"op": "start-capsule", "branch": 10,
                            "program": [ask(10, 1), ask(20, 2), write(5)]})
            mesh.advance(1, 10)
            for src, dst in ((1, 2), (2, 3)):
                transfer = mesh.carry_capsule(src, 10, 17, dst, 10)
                self.assertEqual((transfer["status"], transfer["offset"]), ("stale", 0))
            archive = mesh.invoke(3, {"op": "capsule-origin", "branch": 10})
            self.assertEqual(archive["checkpoint"], {"world": 1, "version": 1, "charts": [chart]})
            self.assertEqual((archive["prefix"], archive["raw_prefix"]), ([[10, 7, 1]], [[110, 70, 0]]))
        with closing(Store(":memory:", 4, NativeKernel())) as receiver:
            invalid = dict(archive, checkpoint=dict(archive["checkpoint"], charts=[]))
            with self.assertRaisesRegex(ValueError, "physical fact"):
                receiver.turn({"op": "install-capsule", "branch": 40, "archive": invalid})
            with self.assertRaisesRegex(ValueError, "unknown branch"):
                receiver.turn({"op": "inspect", "branch": 40})
            legacy = dict(archive)
            del legacy["checkpoint"]
            receiver.turn({"op": "install-capsule", "branch": 40, "archive": legacy})
            stamp = receiver.state("40")["checkpoint"]
            self.assertEqual((stamp["basis"], stamp["version"]), ("observed-prefix", None))

    def test_delayed_offers_follow_the_live_pin_and_writes_settle_once(self):
        row = [10, 7, 1]
        first, second = pin(10, 2, 40), pin(10, 3, 40)
        with Mesh(self.members) as mesh:
            for donor in (2, 3):
                mesh.invoke(donor, {"op": "publish-capsule-replies", "root": 40, "facts": [row]})
            cut(mesh, 1, 0, pins=[first], grants=[5])
            mesh.invoke(1, {"op": "start-capsule", "branch": 10, "program": [ask(10, 1), write(5)]})
            old = mesh.send_capsule_query(1, 10)
            cut(mesh, 1, 1, pins=[second])
        with Mesh(self.members) as mesh:
            lost = mesh.receive_capsule_query(old)
            self.assertEqual(lost["status"], "displaced")
            state = mesh.invoke(1, {"op": "inspect", "branch": 10})
            self.assertEqual((state["prefix"], state["objects"]), ([], []))
            current = mesh.send_capsule_query(1, 10)
            self.assertEqual((old["world"], current["world"]), (2, 3))
        denials = self.race(lambda mesh: mesh.receive_capsule_query(current))
        self.assertEqual([d["status"] for d in denials], ["denied", "denied"])
        self.assertEqual(sorted(d["duplicate"] for d in denials), [False, True])
        with Mesh(self.members) as mesh:
            self.assertEqual(mesh.receive_capsule_query(old), dict(lost, duplicate=True))
            cut(mesh, 1, 2, pins=[second], grants=[5])
        writes = self.race(lambda mesh: mesh.advance(1, 10))
        self.assertEqual([w["status"] for w in writes], ["wrote", "wrote"])
        self.assertEqual(sorted(w["duplicate"] for w in writes), [False, True])
        with Mesh(self.members) as mesh:
            self.assertEqual(mesh.receive_capsule_query(current)["status"], "denied")
            state = mesh.invoke(1, {"op": "inspect", "branch": 10})
            self.assertEqual(state["prefix"], [row])
            self.assertEqual([(o["key"], o["version"], o["value"]) for o in state["objects"]],
                             [(5, 1, writes[0]["value"])])
            self.assertEqual(sum(e["op"] == "capsule-write" for e in state["events"]), 1)

    def test_stale_import_retains_the_sealed_tape_and_a_child_can_replace_its_future(self):
        a, b, c, d = [10, 7, 1], [20, 41, 0], [30, 5, 0], [40, 8, 1]
        old = [ask(10, 1), ask(20, 2), ask(30, 3), write(5)]
        revised = [old[0], ask(40, 2), write(8)]
        with Mesh(self.members) as mesh:
            for donor in (1, 3):
                mesh.invoke(donor, {"op": "publish-capsule-replies", "root": 60, "facts": [b]})
            cut(mesh, 1, 0, facts=[a], pins=[pin(20, 3, 60)])
            cut(mesh, 2, 0, facts=[a, d], pins=[pin(20, 1, 60)], grants=[8])
            mesh.invoke(1, {"op": "start-capsule", "branch": 10, "program": old})
            past = mesh.advance(1, 10, budget=3)
            self.assertEqual((past["status"], past["prefix"]), ("parked", [a, b]))
            admission = mesh.carry_capsule(1, 10, 70, 2, 11)
            self.assertEqual((admission["status"], admission["offset"], admission["prefix"]),
                             ("stale", 1, [a]))
        with Mesh(self.members) as mesh:
            origin = mesh.invoke(2, {"op": "capsule-origin", "branch": 11})
            self.assertEqual((origin["program"], origin["prefix"]), (old, [a, b]))
            self.assertEqual([(e["question"]["world"], e["question"]["root"], e["row"])
                              for e in origin["evidence"]], [(3, 60, b)])
            state = mesh.invoke(2, {"op": "inspect", "branch": 11})
            self.assertEqual((state["prefix"], state["objects"]), ([a, b], []))

            fork = {"op": "fork", "branch": 11, "child": 12, "program": revised}
            invalid = mesh.invoke(2, dict(fork, keep=2))
            self.assertEqual((invalid["status"], invalid["offset"]), ("edit", 1))
            with self.assertRaises(ValueError):
                mesh.invoke(2, {"op": "inspect", "branch": 12})
            adopted = mesh.invoke(2, dict(fork, keep=1))
            self.assertEqual((adopted["status"], adopted["prefix"]), ("yield", [a]))
            out = mesh.advance(2, 12)
            self.assertEqual((out["status"], out["prefix"], out["grant"]), ("wrote", [a, d], 8))
            child = mesh.invoke(2, {"op": "inspect", "branch": 12})
            self.assertEqual([(o["key"], o["version"]) for o in child["objects"]], [(8, 1)])
            self.assertEqual(mesh.invoke(2, dict(fork, keep=1)), dict(adopted, duplicate=True))
            with self.assertRaises(ValueError):
                mesh.invoke(2, dict(fork, keep=0))

            cut(mesh, 1, 1, facts=[a, c], pins=[pin(20, 3, 60)], grants=[5])
            self.assertEqual(mesh.advance(1, 10)["prefix"], [a, b, c])
            self.assertEqual(mesh.carry_capsule(1, 10, 70, 2, 11), dict(admission, duplicate=True))
            with self.assertRaises(ValueError):
                mesh.carry_capsule(1, 10, 70, 2, 11, program=revised)
            mesh.invoke(1, {"op": "start-capsule", "branch": 13, "program": old})
            with self.assertRaises(ValueError):
                mesh.carry_capsule(1, 13, 70, 2, 14)
            self.assertEqual(mesh.invoke(2, {"op": "capsule-origin", "branch": 11}), origin)


if __name__ == "__main__":
    unittest.main()
