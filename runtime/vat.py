#!/usr/bin/env python3
"""Serve one vat over JSON lines. All carry operations run in the external ML kernel."""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, replace
import json
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
CODES = ("echo", "other")
INSTRUCTIONS = ("home", "first", "tip", "flip", "if-arrival")
SLOTS = ("lhs", "rhs")
EVENTS = ("idle", "swap", "grow")
ADDRESSES = ("old-lhs", "old-rhs", "arrival")
SEPARATOR = 9


class Refused(ValueError):
    """The vat refused this turn and retained its last image."""


class ExpiredCut(Refused):
    """A once-admitted observation no longer belongs to the receiving cut."""


class AvailableRead(ExpiredCut):
    """A previously suspended read has an answer at the same interpretation."""
    def __init__(self, ticket):
        super().__init__("the signal evidence changed as a pending read became available")
        self.ticket = ticket


def named(value, names):
    if value not in names:
        raise Refused("invalid value, expected one of " + ", ".join(names))
    return value


def receipt_tokens(value):
    if not isinstance(value, list) or any(type(n) is not int for n in value):
        raise Refused("receipt must be an integer list")
    if value.count(SEPARATOR) != 1 or any(n not in (0, 1, 2, SEPARATOR) for n in value):
        raise Refused("invalid receipt encoding")
    return tuple(value)


def read_code(value):
    if isinstance(value, list):
        return tuple(named(instruction, INSTRUCTIONS) for instruction in value)
    return named(value, CODES)


@dataclass(frozen=True)
class Settlement:
    receipt: tuple
    result: str


@dataclass(frozen=True)
class Image:
    version: int
    code: str | tuple
    slot: str
    events: tuple
    settled: Settlement | None

    def snapshot(self):
        return json.dumps(asdict(self), separators=(",", ":"), sort_keys=True)

    @classmethod
    def decode(cls, snapshot):
        if not isinstance(snapshot, str):
            raise Refused("image must be a JSON string")
        data = json.loads(snapshot)
        if not isinstance(data, dict) or set(data) != {"version", "code", "slot", "events", "settled"}:
            raise Refused("invalid image fields")
        if type(data["version"]) is not int or data["version"] != 1:
            raise Refused("unsupported image version")
        if not isinstance(data["events"], list):
            raise Refused("events must be a list")
        settlement = data["settled"]
        if settlement is not None:
            if not isinstance(settlement, dict) or set(settlement) != {"receipt", "result"}:
                raise Refused("invalid settlement fields")
            settlement = Settlement(receipt_tokens(settlement["receipt"]),
                                    named(settlement["result"], ADDRESSES))
        return cls(1, read_code(data["code"]), named(data["slot"], SLOTS),
                   tuple(named(e, EVENTS) for e in data["events"]), settlement)


class Kernel:
    def __init__(self, executable):
        self.executable = executable

    def call(self, command, image, suffix, refusal="carry refused"):
        # Both closure forms capture exactly one side. The program commands have a zero header.
        opcode = CODES.index(image.code) if isinstance(image.code, str) else 0
        tokens = [command, opcode, SLOTS.index(image.slot), *suffix]
        line = " ".join(map(str, tokens)) + "\n"
        result = subprocess.run([self.executable], input=line, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(f"kernel exited {result.returncode}: {result.stderr.strip()}")
        fields = result.stdout.split()
        if fields == ["0"]:
            raise Refused(refusal)
        if fields == ["2"]:
            raise Refused("kernel refused malformed input")
        if not fields or fields[0] != "1" or any(not n.isascii() or not n.isdigit() for n in fields):
            raise RuntimeError(f"invalid kernel response: {result.stdout!r}")
        return [int(n) for n in fields[1:]]

    @staticmethod
    def events(image):
        # Images record chronological turns. HOL event and receipt lists are newest first.
        return [EVENTS.index(event) for event in reversed(image.events)]

    def candidates(self, image):
        values = self.call(0, image, self.events(image))
        if any(n >= len(ADDRESSES) for n in values):
            raise RuntimeError("invalid candidate from kernel")
        return [ADDRESSES[n] for n in values]

    def check_pending(self, image):
        if not self.candidates(image):
            raise Refused("no legal targets for pending image")

    def check_code(self, image):
        if isinstance(image.code, tuple):
            result = self.call(4, image, [INSTRUCTIONS.index(i) for i in image.code],
                               refusal="invalid continuation program")
            if result:
                raise RuntimeError("invalid program validation result")

    def issue(self, image, target):
        return list(receipt_tokens(self.call(1, image, [ADDRESSES.index(target), *self.events(image)])))

    def restore(self, image, receipt, *, already_settled=False):
        suffix = [*self.events(image), SEPARATOR, *receipt]
        if isinstance(image.code, tuple):
            command = 6 if already_settled else 5
            program = [INSTRUCTIONS.index(i) for i in image.code]
            suffix = [*program, SEPARATOR, *suffix]
        else:
            command = 3 if already_settled else 2
        refusal = "continuation already resumed" if already_settled else "carry refused"
        values = self.call(command, image, suffix, refusal)
        if already_settled:
            raise RuntimeError("kernel accepted a completed continuation")
        if len(values) != 1 or values[0] >= len(ADDRESSES):
            raise RuntimeError("invalid result from kernel")
        return ADDRESSES[values[0]]


class Vat:
    def __init__(self, kernel):
        self.kernel = kernel
        self.image = None

    def turn(self, request):
        if not isinstance(request, dict):
            raise Refused("request must be an object")
        op = request.get("op")
        if op == "status":
            return asdict(self.image) if self.image else None
        if op in ("suspend", "install"):
            if self.image is not None:
                raise Refused("vat already occupied")
            if op == "install":
                image = Image.decode(request.get("image"))
            else:
                image = Image(1, read_code(request.get("code")),
                              named(request.get("slot"), SLOTS), (), None)
            self.kernel.check_code(image)
            if image.settled is None:
                self.kernel.check_pending(image)
            elif self.kernel.restore(image, image.settled.receipt) != image.settled.result:
                raise Refused("result does not match receipt")
            self.image = image
            return True
        if self.image is None:
            raise Refused("vat is empty")
        if op == "snapshot":
            return self.image.snapshot()
        if op == "resume":
            receipt = receipt_tokens(request.get("receipt"))
            result = self.kernel.restore(self.image, receipt, already_settled=self.image.settled is not None)
            self.image = replace(self.image, settled=Settlement(receipt, result))
            return result
        if self.image.settled is not None:
            raise Refused("continuation already resumed")
        if op == "candidates":
            return self.kernel.candidates(self.image)
        if op == "step":
            event = named(request.get("event"), EVENTS)
            image = replace(self.image, events=(*self.image.events, event))
            self.kernel.check_pending(image)
            self.image = image
            return True
        if op == "issue":
            return self.kernel.issue(self.image, named(request.get("target"), ADDRESSES))
        raise Refused("unknown operation")


def main():
    if not __package__:
        sys.path.insert(0, str(ROOT))
    from runtime.language import decimal_integer

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, default=os.environ.get("VAT_KERNEL", ROOT / "cake/vat-worker"))
    parser.add_argument("--store", type=Path, help="open a durable query resident at this SQLite path")
    parser.add_argument("--world", type=decimal_integer, help="world ID of the durable resident")
    args = parser.parse_args()
    if (args.store is None) != (args.world is None):
        parser.error("--store and --world are used together")
    if args.store is not None:
        from runtime.language import NativeKernel
        from runtime.resident import serve
        serve(args.store, args.world, NativeKernel(args.kernel.resolve()))
        return
    vat = Vat(Kernel(args.kernel.resolve()))
    for line in sys.stdin:
        try:
            reply = {"ok": True, "value": vat.turn(json.loads(line))}
        except (ValueError, RecursionError, OSError, RuntimeError) as error:
            reply = {"ok": False, "error": str(error)}
        print(json.dumps(reply, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
