"""Independent processes sharing one trusted custodian's durable store."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Barrier
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from examples.resident_query import Custodian


def concurrent_requests(first, second):
    rendezvous = Barrier(2)

    def run(request):
        rendezvous.wait(timeout=10)
        return request()

    with ThreadPoolExecutor(max_workers=2) as pool:
        both = [pool.submit(run, request) for request in (first, second)]
        return [result.result(timeout=30) for result in both]


def put(key, version, value, cite):
    return {"put": {"key": key, "version": version, "value": value, "cite": cite}}


def ask(world, root, method, arg):
    return {"ask": {"world": world, "root": root, "method": method, "arg": arg}}


def interrupt_edit(path, world, branch):
    """Exit after writing the object and journal row, before advancing the resident."""
    from runtime.language import NativeKernel
    from runtime.resident import Store

    class InterruptedStore(Store):
        def save(self, branch_id, next_state):
            observed = self.inspect(branch_id, self.state(branch_id))
            if (observed["pc"] == 0 and next_state["pc"] == 1
                    and observed["objects"][0]["version"] == 1
                    and observed["events"][-1]["op"] == "put"):
                os._exit(73)
            raise AssertionError("crash did not reach the intended transaction boundary")

    store = InterruptedStore(path, world, NativeKernel())
    store.turn({"op": "tick", "branch": branch})
    raise AssertionError("tick returned without the injected exit")


class StoreTests(unittest.TestCase):
    def setUp(self):
        resources = ExitStack()
        self.addCleanup(resources.close)
        directory = resources.enter_context(tempfile.TemporaryDirectory())
        self.path = Path(directory) / "custodian.db"
        self.world = 13
        self.first = resources.enter_context(Custodian(self.path, self.world))
        self.second = resources.enter_context(Custodian(self.path, self.world))

    def test_two_processes_advance_one_edit_once(self):
        branch = 22
        self.first.call("start", branch=branch, program=[put(3, 0, 12, [])])
        turns = concurrent_requests(
            lambda: self.first.call("tick", branch=branch),
            lambda: self.second.call("tick", branch=branch),
        )
        self.assertCountEqual([turn["op"] for turn in turns], ["put", "done"])
        observation = self.second.call("inspect", branch=branch)
        self.assertEqual(observation["pc"], 1)
        self.assertEqual([(cell["key"], cell["version"], cell["value"])
                          for cell in observation["objects"]], [(3, 1, 12)])

    def test_crash_between_effect_and_checkpoint_rolls_back_both(self):
        branch = 22
        self.first.call("start", branch=branch, program=[put(3, 0, 12, [])])
        self.first.close()
        self.second.close()
        crashed = subprocess.run([sys.executable, "-B", __file__, "--interrupt-edit",
                                  str(self.path), str(self.world), str(branch)],
                                 capture_output=True, text=True, timeout=30)
        self.assertEqual(crashed.returncode, 73, crashed.stderr)
        with Custodian(self.path, self.world) as reboot:
            recovered = reboot.call("inspect", branch=branch)
            self.assertEqual(recovered["pc"], 0)
            self.assertEqual(recovered["objects"], [])
            self.assertEqual([entry["op"] for entry in recovered["events"]], ["start"])
            self.assertEqual(reboot.call("tick", branch=branch)["version"], 1)
            self.assertEqual(reboot.call("tick", branch=branch)["op"], "done")
        with Custodian(self.path, self.world) as verifier:
            events = verifier.call("inspect", branch=branch)["events"]
            self.assertEqual([entry["op"] for entry in events], ["start", "put"])

    def test_competing_root_publications_commit_one_snapshot(self):
        left = [[4, 5, 11], [4, 6, 101]]
        right = [[4, 5, 22], [4, 6, 202]]
        replies = concurrent_requests(
            lambda: self.first.send("publish", root=8, entries=left),
            lambda: self.second.send("publish", root=8, entries=right),
        )
        self.assertCountEqual([reply["ok"] for reply in replies], [True, False])
        committed = left if replies[0]["ok"] else right
        self.second.call("publish", root=8, entries=committed)
        for slot, (method, arg, expected) in enumerate(committed):
            q = [2, 3, slot, self.world, 8, method, arg]
            self.assertEqual(self.first.call("answer", question=q), [*q, expected])
            self.assertEqual(self.second.call("explain", question=q), [*q, expected])

        # An independently valid query under the same slot cannot supersede its issued row.
        issued = [2, 3, 0, self.world, 8, 4, 5]
        changed = [*issued[:-1], 6]
        self.assertFalse(self.second.send("answer", question=changed)["ok"])
        self.assertEqual(self.first.call("answer", question=issued), [*issued, committed[0][2]])

    def test_store_refuses_another_world(self):
        self.first.call("publish", root=8, entries=[[4, 5, 11]])
        q = [2, 3, 0, self.world + 1, 8, 4, 5]
        proc = subprocess.run(
            [sys.executable, str(ROOT / "runtime/vat.py"),
             "--store", str(self.path), "--world", str(self.world + 1)],
            input=json.dumps({"op": "answer", "question": q}) + "\n",
            capture_output=True, text=True, timeout=15,
        )
        if proc.returncode == 0:
            failure = json.loads(proc.stdout)
            self.assertFalse(failure["ok"])
            reason = failure["error"]
        else:
            reason = proc.stderr
        self.assertIn("world", reason.lower())
        q[3] = self.world
        self.assertEqual(self.second.call("answer", question=q), [*q, 11])

    def test_fork_keeps_evidence_and_reissues_only_its_own_wait(self):
        parent, child = 3, 4
        self.first.call("publish", root=8, entries=[[4, 5, 11], [4, 11, 22]])
        program = [put(3, 0, 12, []),
                   ask(self.world, 8, 4, 5),
                   ask(self.world, 8, 4, {"field": [0, "answer"]}),
                   put(3, 1, {"field": [1, "answer"]}, [1])]
        self.first.call("start", branch=parent, program=program)
        self.first.call("tick", branch=parent)
        q1 = self.first.call("tick", branch=parent)["question"]
        fact = self.second.call("answer", question=q1)
        self.first.call("deliver", branch=parent, statement=fact)
        q2 = self.first.call("tick", branch=parent)["question"]
        parent_row = self.second.call("answer", question=q2)

        self.first.call("fork", branch=parent, child=child)
        child_q = self.second.call("tick", branch=child)["question"]
        self.assertEqual(child_q, [q2[0], child, *q2[2:]])
        self.assertFalse(self.second.send("deliver", branch=child, statement=parent_row)["ok"])
        self.assertEqual(self.second.call("inspect", branch=child)["rows"], [fact])
        child_row = self.first.call("answer", question=child_q)
        admitted = concurrent_requests(
            lambda: self.first.call("deliver", branch=child, statement=child_row),
            lambda: self.second.call("deliver", branch=child, statement=child_row),
        )
        self.assertCountEqual([reply["duplicate"] for reply in admitted], [False, True])
        effect = self.second.call("tick", branch=child)
        self.assertEqual(effect["op"], "put")
        self.assertEqual(effect["citations"], [child_row])
        self.assertEqual([(c["version"], c["value"]) for c in
                          self.second.call("inspect", branch=child)["objects"]], [(2, 22)])
        original = self.first.call("inspect", branch=parent)
        self.assertEqual(original["rows"], [fact])
        self.assertEqual(original["pending"], q2)
        self.assertEqual([(c["version"], c["value"]) for c in original["objects"]], [(1, 12)])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--interrupt-edit"]:
        interrupt_edit(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        unittest.main()
