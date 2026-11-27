"""Process-level conformance fixtures for the liveVat HOL theory and its wire kernel."""

from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]


class Client:
    def __init__(self, process):
        self.process = process

    def send(self, op, **fields):
        self.process.stdin.write(json.dumps({"op": op, **fields}) + "\n")
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise AssertionError(f"vat exited unexpectedly ({self.process.poll()})")
        return json.loads(line)

    def call(self, op, **fields):
        reply = self.send(op, **fields)
        if not reply["ok"]:
            raise AssertionError(f"{op} failed: {reply['error']}")
        return reply["value"]

    def step(self, *events):
        for event in events:
            self.call("step", event=event)


@contextmanager
def worker():
    with subprocess.Popen([sys.executable, str(ROOT / "runtime/vat.py")], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as process:
        try:
            yield Client(process)
        finally:
            process.stdin.close()
            process.wait(timeout=10)


class TransportTests(unittest.TestCase):
    def test_same_image_same_arrival_different_resumptions(self):
        with worker() as parent, worker() as straight, worker() as crossed:
            self.assertEqual(len({v.process.pid for v in (parent, straight, crossed)}), 3)
            parent.call("suspend", code="echo", slot="lhs")
            original = parent.call("snapshot")
            for branch in (straight, crossed):
                self.assertIsNone(branch.call("status"))
                branch.call("install", image=original)
                self.assertEqual(branch.call("snapshot"), original)

            straight.step("idle", "idle")
            crossed.step("swap", "swap")
            stale = straight.call("issue", target="old-lhs")
            for branch in (straight, crossed):
                self.assertEqual(branch.call("candidates"), ["old-lhs"])
                branch.step("grow")
                self.assertEqual(branch.call("candidates"), ["old-lhs", "arrival"])

            # Same closure, same reachable endpoints, same chosen target. Only the route differs.
            a = straight.call("issue", target="arrival")
            b = crossed.call("issue", target="arrival")
            self.assertEqual(a, [2, 0, 0, 9, 2, 0, 0])
            self.assertEqual(b, [2, 1, 1, 9, 2, 0, 1])
            before = crossed.call("snapshot")
            self.assertFalse(crossed.send("step", event="grow")["ok"])
            self.assertEqual(crossed.call("snapshot"), before)
            self.assertFalse(crossed.send("resume", receipt=a)["ok"])
            self.assertEqual(crossed.call("snapshot"), before)
            # This carry names the correct route and endpoint but lies about its intermediate slot.
            self.assertFalse(crossed.send("resume", receipt=b[:-1] + [0])["ok"])
            self.assertEqual(crossed.call("snapshot"), before)
            self.assertFalse(straight.send("resume", receipt=stale)["ok"])
            self.assertEqual(straight.call("resume", receipt=a), "old-lhs")
            self.assertEqual(crossed.call("snapshot"), before)
            self.assertEqual(crossed.call("resume", receipt=b), "old-rhs")
            crossed_done = crossed.call("snapshot")
            self.assertFalse(crossed.send("resume", receipt=b)["ok"])
            self.assertFalse(crossed.send("install", image=original)["ok"])
            self.assertEqual(crossed.call("snapshot"), crossed_done)

            self.assertEqual(parent.call("snapshot"), original)
            own = parent.call("issue", target="old-lhs")
            self.assertEqual(own, [9])
            self.assertEqual(parent.call("resume", receipt=own), "old-lhs")
            self.assertEqual(crossed.call("snapshot"), crossed_done)
            self.assertEqual(straight.call("status")["settled"], {"receipt": a, "result": "old-lhs"})

    def test_resume_after_sender_exit_and_check_finished_import(self):
        # Save after a turn. Both the sender and the first recipient exit before the final install.
        with worker() as sender:
            sender.call("suspend", code="other", slot="lhs")
            sender.step("swap")
            saved = sender.call("snapshot")
        with worker() as recipient:
            recipient.call("install", image=saved)
            recipient.step("swap", "grow")
            receipt = recipient.call("issue", target="arrival")
            self.assertEqual(receipt, [2, 1, 1, 9, 2, 0, 1])
            # Same capture and route as the crossed fork above. Changing the opcode changes the reply.
            self.assertEqual(recipient.call("resume", receipt=receipt), "old-lhs")
            done = recipient.call("snapshot")
        with worker() as receiver:
            tampered = json.loads(done)
            tampered["settled"]["result"] = "old-rhs"
            self.assertFalse(receiver.send("install", image=json.dumps(tampered))["ok"])
            self.assertIsNone(receiver.call("status"))
            receiver.call("install", image=done)
            self.assertEqual(receiver.call("snapshot"), done)
            self.assertFalse(receiver.send("resume", receipt=receipt)["ok"])
            self.assertEqual(receiver.call("snapshot"), done)

    def test_captured_slot_controls_admission(self):
        with worker() as source, worker() as child:
            source.call("suspend", code="echo", slot="rhs")
            child.call("install", image=source.call("snapshot"))
            source.step("grow")
            unchanged = source.call("snapshot")
            self.assertFalse(source.send("issue", target="arrival")["ok"])
            self.assertEqual(source.call("snapshot"), unchanged)
            child.step("swap", "grow")
            good = child.call("issue", target="arrival")
            self.assertEqual(good, [2, 1, 9, 2, 0])
            self.assertEqual(child.call("resume", receipt=good), "old-lhs")
            old = source.call("issue", target="old-rhs")
            self.assertEqual(source.call("resume", receipt=old), "old-rhs")

    def test_first_growth_can_resume_at_the_new_address(self):
        with worker() as child:
            child.call("suspend", code="echo", slot="lhs")
            child.step("grow")
            receipt = child.call("issue", target="arrival")
            self.assertEqual(receipt, [2, 9, 2])
            self.assertEqual(child.call("resume", receipt=receipt), "arrival")

    def test_authored_continuation_survives_transfer(self):
        program = ["tip", "first", "home", "if-arrival"]
        with worker() as source, worker() as arrival:
            for bad_program in ([], ["flip"], ["home", "first"], ["home", "if-arrival"]):
                reply = source.send("suspend", code=bad_program, slot="lhs")
                self.assertEqual(reply, {"ok": False, "error": "invalid continuation program"})
                self.assertIsNone(source.call("status"))
            source.call("suspend", code=program, slot="lhs")
            source.step("swap", "swap", "grow")
            snapshot = source.call("snapshot")
            self.assertEqual(json.loads(snapshot)["code"], program)
            arrival.call("install", image=snapshot)
            self.assertEqual(arrival.call("snapshot"), snapshot)
            # The program chooses the first intermediate slot only when the current tip is Arrival.
            on_old = source.call("issue", target="old-lhs")
            on_arrival = arrival.call("issue", target="arrival")
            self.assertEqual(source.call("resume", receipt=on_old), "old-lhs")
            self.assertEqual(arrival.call("resume", receipt=on_arrival), "old-rhs")
            done = arrival.call("snapshot")
            self.assertFalse(arrival.send("resume", receipt=on_arrival)["ok"])
            self.assertEqual(arrival.call("snapshot"), done)
        with worker() as moved:
            moved.call("install", image=done)
            self.assertEqual(moved.call("snapshot"), done)


if __name__ == "__main__":
    unittest.main()
