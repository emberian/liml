#!/usr/bin/env python3
"""A single trusted coordinator. Each member command starts one private vat worker."""

import argparse
from contextlib import suppress
from dataclasses import dataclass, field
from pathlib import Path
import subprocess
import sys
from threading import Lock
from uuid import uuid4

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime import json_words


class Worker:
    def __init__(self, member):
        self.process = subprocess.Popen(member["argv"], cwd=member.get("cwd"),
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        text=True, encoding="utf-8")

    def turn(self, request):
        line = json_words.dumps(request) + "\n"
        try:
            self.process.stdin.write(line)
            self.process.stdin.flush()
            response = self.process.stdout.readline()
            if not response:
                raise ValueError("worker closed its reply pipe")
            reply = json_words.loads(response)
            if not isinstance(reply, dict) or type(reply.get("ok")) is not bool:
                raise ValueError("invalid worker reply")
            result = reply["value"] if reply["ok"] else reply["error"]
        except (OSError, KeyError, ValueError) as error:
            # A turn may have committed before the reply was lost. Never replay it.
            self.close()
            raise RuntimeError(f"worker unavailable, turn outcome unknown ({error})") from error
        if not reply["ok"]:
            raise ValueError(result)
        return result

    def close(self):
        with suppress(OSError):
            self.process.stdin.close()
        try:
            self.process.wait(timeout=1)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()


@dataclass(frozen=True)
class Owner:
    member: str
    generation: int
    worker: Worker

    def location(self):
        return {"member": self.member, "generation": self.generation}


@dataclass
class VatSlot:
    # This lock belongs to the logical reference and survives every owner change.
    owner: Owner | None
    lock: Lock = field(default_factory=Lock)


class Cluster:
    def __init__(self, members):
        if not isinstance(members, dict) or not members:
            raise ValueError("configure at least one member")
        for name, spec in members.items():
            if not isinstance(spec, dict) or not isinstance(spec.get("argv"), list) or not spec["argv"]:
                raise ValueError(f"member {name} needs a nonempty argv list")
            if any(not isinstance(arg, str) for arg in spec["argv"]):
                raise ValueError(f"member {name} argv must contain strings")
            if "cwd" in spec and not isinstance(spec["cwd"], str):
                raise ValueError(f"member {name} cwd must be a path string")
        self.members = members
        self.vats = {}
        self.directory_lock = Lock()
        self.closed = False

    def _start(self, member, generation, initial_turn):
        if not isinstance(member, str) or member not in self.members:
            raise ValueError("unknown member")
        worker = Worker(self.members[member])
        try:
            if worker.turn(initial_turn) is not True:
                raise ValueError("worker did not acknowledge installation")
        except BaseException:
            worker.close()
            raise
        return Owner(member, generation, worker)

    def _publish_new(self, owner):
        with self.directory_lock:
            if not self.closed:
                ref = "vat:" + uuid4().hex
                self.vats[ref] = VatSlot(owner)
                return ref
        owner.worker.close()
        raise ValueError("cluster is closed")

    def turn(self, request):
        if not isinstance(request, dict):
            raise ValueError("request must be an object")
        op = request.get("op")
        member = request.get("member")
        ref = request.get("vat")
        with self.directory_lock:
            if self.closed:
                raise ValueError("cluster is closed")
            slot = self.vats.get(ref) if isinstance(ref, str) else None
        if op == "spawn":
            initial = {"op": "suspend", "code": request.get("code"), "slot": request.get("slot")}
            return self._publish_new(self._start(member, 0, initial))
        if slot is None:
            raise ValueError("unknown vat reference")
        with slot.lock:
            source = slot.owner
            if source is None:
                raise ValueError("unknown vat reference")
            if "if_generation" in request:
                expected = request["if_generation"]
                if type(expected) is not int or expected != source.generation:
                    raise ValueError("stale owner generation")
            if op == "where":
                return source.location()
            if op == "send":
                return source.worker.turn(request.get("turn"))
            if op not in ("fork", "move"):
                raise ValueError("unknown cluster operation")
            if op == "move" and member == source.member:
                return source.location()

            install = {"op": "install", "image": source.worker.turn({"op": "snapshot"})}
            if op == "fork":
                return self._publish_new(self._start(member, 0, install))
            destination = self._start(member, source.generation + 1, install)
            slot.owner = destination  # Handoff commits here, under this vat's turn lock.
            try:
                source.worker.close()
            except OSError as error:
                print(f"failed to retire prior worker for {ref}: {error}", file=sys.stderr)
            return destination.location()

    def close(self):
        with self.directory_lock:
            self.closed = True
            slots = list(self.vats.values())
            self.vats.clear()
        for slot in slots:
            with slot.lock:
                if slot.owner is not None:
                    slot.owner.worker.close()
                    slot.owner = None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("members", type=Path, nargs="?", help="JSON object mapping names to {argv, cwd?}")
    args = parser.parse_args()
    if args.members:
        members = json_words.loads(args.members.read_text())
    else:
        worker = Path(__file__).resolve().parents[1] / "runtime/vat.py"
        members = {name: {"argv": [sys.executable, str(worker)]} for name in ("west", "east")}
    cluster = Cluster(members)
    try:
        for line in sys.stdin:
            try:
                reply = {"ok": True, "value": cluster.turn(json_words.loads(line))}
            except (ValueError, OSError, RuntimeError, RecursionError) as error:
                reply = {"ok": False, "error": str(error)}
            print(json_words.dumps(reply), flush=True)
    finally:
        cluster.close()


if __name__ == "__main__":
    main()
