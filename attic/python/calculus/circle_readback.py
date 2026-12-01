"""Transport an observer from a saved circle fiber to any receiving ticket.

A readback takes a captured frame, the receiving case, an observed cut,
and the receiving ticket. Its optional Nat observer has two free naturals:
variable 0 is the sign tag, variable 1 the payload (n for n >= 0 or -n-1).
Current worker facts are a separate input to the observer judgment.
"""
import argparse
from copy import deepcopy
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from calculus import circle_transport as circle
from calculus.check import check as run_judgment, load
from calculus.notation import fields, nat
from runtime import json_words
from runtime.language import NativeKernel


class _RecordedCall:
    def __init__(self, worker, service, stage, audit):
        self.worker, self.service, self.stage, self.audit = worker, service, stage, audit

    def packet(self, words):
        response = self.worker.packet(words)
        self.audit.append(dict(service=self.service, stage=self.stage, request=words, response=response))
        return response


def _observe(worker, audit, stage, term, ticket, facts):
    tag, payload = circle._signed(ticket)
    doc = {"op": "run", "type": "Nat", "context": [], "facts": facts,
           "quote": {"context": ["Nat", "Nat"], "term": term, "type": "Nat"},
           "arguments": [{"lit": tag}, {"lit": payload}]}
    result = run_judgment(doc, kernel=_RecordedCall(worker, "vat-worker", stage, audit))
    return {k: result[k] for k in ("accepted", "value") if k in result}


def readback(doc, *, facts=None, circle_executable=None, vat_executable=None):
    """Return both transported coordinates and the exact requests and responses."""
    fields(doc, ["op", "frame", "case", "cut", "ticket"], ["observer"])
    if doc["op"] != "circle-readback":
        raise ValueError("expected a circle-readback judgment")
    frame = deepcopy(doc["frame"])
    fields(frame, ["case", "input", "path", "cut", "trace"])
    receiving, cut, ticket = doc["case"], nat(doc["cut"]), doc["ticket"]
    circle._case(receiving)
    circle._signed(ticket)
    worker = NativeKernel(circle_executable or os.environ.get("CIRCLE_TRANSPORT_WORKER")
                          or ROOT / "cake" / "circleTransportWorker")
    audit = []

    def transport(stage, op, **arguments):
        words = circle.packet(dict(op=op, **arguments))
        reply = _RecordedCall(worker, "circleTransportWorker", stage, audit).packet(words)
        return circle.verdict(op, reply)

    report = dict(frame=frame, case=receiving, cut=cut, ticket=ticket, audit=audit)
    # A same-law claim with one cut validates the entire archived trace,
    # including entries later than the chosen cut, and bounds the cut by k.
    gate = transport("validate-cut", "losses", frame=frame, case=frame["case"], modulus=0, cuts=[cut])
    if not gate["accepted"]:
        return dict(report, accepted=False, status="frame-or-cut-refused")
    if gate["losses"]:
        raise RuntimeError("a same-law native comparison reported a loss")

    prefix = frame["path"][:cut]
    reverse = transport("reverse-prefix", "reverse", path=prefix)["path"]
    unturned = transport("undo-receiving", "apply", case=receiving, input=ticket, path=reverse)["value"]
    restored = transport("replay-source", "apply", case=frame["case"], input=unturned, path=prefix)["value"]
    report.update(accepted=True, status="restored", prefix=prefix, inverse=reverse,
                  unturned=unturned, restored=restored)
    if "observer" in doc:
        vat = NativeKernel(vat_executable)
        current_facts = [] if facts is None else facts
        incoming = _observe(vat, audit, "observe-receiving", doc["observer"], ticket, current_facts)
        original = _observe(vat, audit, "observe-restored", doc["observer"], restored, current_facts)
        report["observer"] = dict(accepted=incoming["accepted"] and original["accepted"],
                                  receiving=incoming, restored=original)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="circle-readback JSON judgment, or - for stdin")
    parser.add_argument("--facts", type=Path, help="current fact triples for the typed observer")
    args = parser.parse_args()
    try:
        doc = load(Path("/dev/stdin") if args.file == Path("-") else args.file)
        facts = load(args.facts) if args.facts else None
        print(json_words.dumps(readback(doc, facts=facts), indent=2))
    except (ValueError, OSError, RuntimeError) as error:
        parser.exit(2, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
