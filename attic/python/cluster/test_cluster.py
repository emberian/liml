#!/usr/bin/env python3
"""Move a pending vat between two workers, then race two valid resumptions."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, redirect_stderr
from io import StringIO
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest
from unittest.mock import patch

from host import Cluster


ROOT = Path(__file__).resolve().parents[1]


def docker_member(image):
    argv = ["docker", "run", "--pull=never", "--rm", "-i", "--network=none", "--read-only",
            "--cap-drop=ALL", "--security-opt=no-new-privileges", "--pids-limit=64", "--cpus=1",
            "--memory=768m", "--tmpfs=/opt/vat/build:rw,exec,nosuid,size=96m",
            "--tmpfs=/tmp:rw,nosuid,size=64m"]
    for path in ("runtime/vat.py", "cake/vat-worker", "cake/replay.py", "cake/generated"):
        argv.extend(["--mount", f"type=bind,src={ROOT / path},dst=/opt/vat/{path},readonly"])
    argv.extend(["--entrypoint", "python3", image, "-B", "/opt/vat/runtime/vat.py"])
    return {"argv": argv}


class HandoffTest(unittest.TestCase):
    def test_pending_move(self):
        kernel = Path(os.environ.get("VAT_KERNEL", ROOT / "cake/vat-worker")).resolve()
        argv = [sys.executable, str(ROOT / "runtime/vat.py"), "--kernel", str(kernel)]
        with TemporaryDirectory() as tmp:
            members = {}
            for name in ("west", "east", "unavailable"):
                directory = Path(tmp, name)
                directory.mkdir()
                members[name] = {"argv": argv, "cwd": str(directory)}
            if configured := os.environ.get("VAT_TEST_MEMBERS"):
                endpoints = json.loads(Path(configured).read_text())
                for name in ("west", "east"):
                    members[name] = endpoints[name]
            elif image := os.environ.get("VAT_TEST_DOCKER_IMAGE"):
                members["east"] = docker_member(image)
            # Launch a real destination vat whose kernel cannot validate the install.
            members["unavailable"]["argv"] = [*argv[:-1], str(Path(tmp, "missing-kernel"))]
            cluster = Cluster(members)
            try:
                self.exercise(cluster)
            finally:
                cluster.close()

    def exercise(self, cluster):
        # At Arrival return the opposite departure port; otherwise return the tip.
        program = ["tip", "home", "flip", "tip", "if-arrival"]
        ref = cluster.turn({"op": "spawn", "member": "west", "code": program, "slot": "lhs"})

        def call(op, vat=ref, **fields):
            return cluster.turn({"op": op, "vat": vat, **fields})

        def send(op, vat=ref, **fields):
            return call("send", vat, turn={"op": op, **fields})

        self.assertTrue(send("step", event="grow"))
        old = send("issue", target="old-lhs")
        arrival = send("issue", target="arrival")
        pending = send("snapshot")
        self.assertEqual(json.loads(pending)["code"], program)
        source = cluster.vats[ref].owner.worker.process

        with self.assertRaisesRegex(ValueError, "missing-kernel"):
            call("move", member="unavailable")
        self.assertEqual(call("where"), {"member": "west", "generation": 0})
        self.assertIsNone(source.poll())
        self.assertEqual(send("snapshot"), pending)
        self.assertEqual(send("candidates"), ["old-lhs", "arrival"])

        branch = call("fork", member="east")
        self.assertNotEqual(branch, ref)
        self.assertEqual(call("where", branch), {"member": "east", "generation": 0})
        self.assertEqual(send("snapshot", branch), pending)

        # Hold each read inside its vat's turn until both workers have replied.
        overlap = Barrier(2, timeout=10)
        with ExitStack() as patches:
            for current in (ref, branch):
                worker = cluster.vats[current].owner.worker

                def read_together(request, turn=worker.turn):
                    result = turn(request)
                    overlap.wait()
                    return result

                patches.enter_context(patch.object(worker, "turn", read_together))
            with ThreadPoolExecutor(max_workers=2) as pool:
                self.assertEqual(list(pool.map(lambda v: send("snapshot", v), (ref, branch))), [pending, pending])

        self.assertEqual(call("move", member="east", if_generation=0), {"member": "east", "generation": 1})
        self.assertNotEqual(source.pid, cluster.vats[ref].owner.worker.process.pid)
        self.assertIsNotNone(source.poll())
        self.assertEqual(send("snapshot"), pending)
        with self.assertRaisesRegex(ValueError, "stale owner generation"):
            call("send", if_generation=0, turn={"op": "resume", "receipt": old})

        slot = cluster.vats[ref]
        lock = slot.lock
        contended = Event()

        class ObserveContention:
            def __enter__(self):
                if not lock.acquire(blocking=False):
                    contended.set()
                    lock.acquire()

            def __exit__(self, *_):
                lock.release()

        worker_turn = slot.owner.worker.turn

        def wait_for_competitor(request):
            self.assertTrue(contended.wait(timeout=10), "competing turn never queued")
            return worker_turn(request)

        def race(receipt):
            try:
                return send("resume", receipt=receipt)
            except ValueError:
                return None

        with patch.object(slot, "lock", ObserveContention()), patch.object(slot.owner.worker, "turn", wait_for_competitor):
            with ThreadPoolExecutor(max_workers=2) as pool:
                old_result, arrival_result = pool.map(race, (old, arrival))
        self.assertIn((old_result, arrival_result), (("old-lhs", None), (None, "old-rhs")))
        winner = old_result or arrival_result
        self.assertEqual(send("status")["settled"]["result"], winner)

        # A fork has its own admission right. It may choose the loser's receipt.
        other, expected = (arrival, "old-rhs") if old_result else (old, "old-lhs")
        self.assertEqual(send("resume", branch, receipt=other), expected)
        finished = send("snapshot")
        east = cluster.vats[ref].owner.worker
        try:
            with patch.object(east, "close", side_effect=OSError("injected failure")), redirect_stderr(StringIO()) as log:
                self.assertEqual(call("move", member="west"), {"member": "west", "generation": 2})
                self.assertIn("failed to retire", log.getvalue())
        finally:
            east.close()
        self.assertEqual(send("snapshot"), finished)
        with self.assertRaises(ValueError):
            send("resume", receipt=other)
        self.assertEqual(send("snapshot"), finished)


if __name__ == "__main__":
    unittest.main(verbosity=2)
