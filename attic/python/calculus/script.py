"""Compile and run conversion scripts over historical dependent request frames."""
import argparse
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.check import load
from calculus.notation import fields, nat, sequence
from calculus.requests import case_pairs, growth_branch, growth_packet, profile, selection
from runtime import json_words
from runtime.language import NativeKernel


def _constructor(value, what):
    if not isinstance(value, dict) or len(value) != 1:
        raise ValueError(f"expected one {what} constructor")
    return next(iter(value.items()))


def phase_word(value):
    if value == "now":
        return 0
    return 1 + nat(fields(value, ["past"])["past"])


def _action(action, schedule):
    constructor, argument = _constructor(action, "action")
    if constructor in ("capture", "return"):
        return [0 if constructor == "capture" else 3, nat(argument)]
    if constructor not in ("reload", "issue"):
        raise ValueError(f"unknown script action {constructor!r}")
    if argument == "keep":
        return [1 if constructor == "reload" else 2]

    fields(argument, ["select"], ["fresh", "donors", "seams"])
    mode, selected = (0, 0) if argument["select"] is None else selection(argument["select"])
    fresh = [nat(case) for case in sequence(argument.get("fresh", []), "fresh")]
    donors = [growth_branch(row, schedule) for row in sequence(argument.get("donors", []), "donors")]
    seams = case_pairs(argument.get("seams", []), "seams")
    return [4 if constructor == "reload" else 5, mode, selected, len(fresh), len(donors), len(seams),
            *fresh, *(n for row in donors for n in row), *(n for row in seams for n in row)]


def compile_script(source, schedule="exact"):
    """Elaborate source into the relative-jump rows of csc_layout."""
    if schedule not in ("exact", "exchange"):
        raise ValueError("schedule must be 'exact' or 'exchange'")
    code = []

    def emit(node):
        if node == "id":
            return
        tag, operands = _constructor(node, "script")
        if tag == "do":
            phase, action = sequence(operands, "do", 2)
            code.append([0, phase_word(phase), *_action(action, schedule)])
        elif tag == "seq":
            for child in sequence(operands, "seq"):
                emit(child)
        elif tag == "if":
            phase, field, value, yes, no = sequence(operands, "if", 5)
            guard = len(code)
            code.append([1, phase_word(phase), nat(field), nat(value)])
            emit(yes)
            jump = len(code)
            code.append([2])
            code[guard].append(jump - guard)
            emit(no)
            code[jump].append(len(code) - jump - 1)
        else:
            raise ValueError(f"unknown script constructor {tag!r}")

    emit(source)
    return code


def initial_checkpoint(program, request):
    if not isinstance(request, dict) or request.get("op") != "grow-request" or "facts" in request:
        raise ValueError("a script starts from a grow-request with facts supplied by its custodian")
    code = compile_script(program, request.get("schedule", "exact"))
    # Opcode 23's payload is the canonical request inside an open script frame.
    body = growth_packet(request, [], [])[1:]
    return {"pc": 0, "code": code, "history": [[8, *body]], "path": []}


def _block(words):
    return [len(words), *words]


def _batch(rows):
    return [len(rows), *(n for row in rows for n in _block(row))]


def _words(words, label):
    return [nat(n) for n in sequence(words, label)]


def _rows(rows, label):
    return [_words(row, label) for row in sequence(rows, label)]


def _checkpoint_words(checkpoint):
    fields(checkpoint, ["pc", "code", "history", "path"])
    return [nat(checkpoint["pc"]),
            *_batch(_rows(checkpoint["code"], "code")), *_batch(_rows(checkpoint["history"], "history")),
            *_batch(_rows(checkpoint["path"], "path"))]


def script_packet(checkpoint, facts, fuel):
    return [33, nat(fuel), len(sequence(facts, "facts")), *profile(facts), *_checkpoint_words(checkpoint)]


STATUS = ("done", "paused", "missing-cut", "refused")


def receipt_words(result):
    """Re-encode the native reply independently of derived trace and display fields."""
    return [1, STATUS.index(result["status"]), nat(result["remaining_fuel"]),
            *_block(_words(result["detail"], "detail")), *_checkpoint_words(result["checkpoint"])]


class _Reader:
    def __init__(self, words):
        self.words = words
        self.pos = 0

    def word(self):
        if self.pos == len(self.words):
            raise ValueError("truncated script worker response")
        n = nat(self.words[self.pos])
        self.pos += 1
        return n

    def block(self):
        length = self.word()
        end = self.pos + length
        if end > len(self.words):
            raise ValueError("truncated script worker block")
        result = self.words[self.pos:end]
        self.pos = end
        return result

    def batch(self):
        return [self.block() for _ in range(self.word())]

    def finish(self):
        if self.pos != len(self.words):
            raise ValueError("trailing words in script response")


def observed(frame):
    if frame[:1] == [8]:
        return []
    if frame[:1] == [1]:
        return frame
    if len(frame) >= 3:
        tag, count, size = frame[:3]
        if len(frame) >= 3 + size:
            if tag == 5 and size == count:
                return [5, *frame[3:3 + size]]
            if tag == 7 and size == count + 6:
                return [7, *frame[3 + count:3 + size]]
    raise ValueError("unrecognized script frame in worker response")


def event_view(event):
    reader = _Reader(event)
    phase = reader.word()
    action, origin, result = reader.block(), reader.block(), reader.block()
    reader.finish()
    tags = ("capture", "reload", "issue", "return", "reload", "issue")
    if not action or action[0] >= len(tags):
        raise ValueError("invalid script action in worker trace")
    return {"phase": "now" if phase == 0 else {"past": phase - 1}, "action": tags[action[0]],
            "action_words": action, "origin": observed(origin), "result": observed(result)}


def execute(checkpoint, facts, fuel, kernel=None):
    """Run a single native quantum and present its newest-first path chronologically."""
    reply = (kernel if kernel is not None else NativeKernel()).packet(script_packet(checkpoint, facts, fuel))
    if reply == [2]:
        raise ValueError("opcode 33 rejected the script packet; check the image and worker release")
    reader = _Reader(reply)
    if reader.word() != 1:
        raise ValueError("unexpected script worker response")
    status = reader.word()
    if status > 3:
        raise ValueError("unknown script worker status")
    remaining, detail = reader.word(), reader.block()
    image = {"pc": reader.word(), "code": reader.batch(), "history": reader.batch(), "path": reader.batch()}
    reader.finish()
    if image["code"] != checkpoint["code"] or not image["history"]:
        raise ValueError("script worker returned a different program or an empty frame history")
    return {"status": STATUS[status], "remaining_fuel": remaining,
            "detail": detail, "checkpoint": image, "words": observed(image["history"][0]),
            "trace": [event_view(event) for event in reversed(image["path"])]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="JSON object with program, request and optional facts")
    parser.add_argument("--compile", action="store_true", help="emit the initial portable code and frame")
    parser.add_argument("--fuel", type=int, help="number of primitive attempts for this quantum (default: row count)")
    parser.add_argument("--checkpoint", type=Path, help="resume a previous run's checkpoint")
    parser.add_argument("--facts", type=Path, help="replace the source's live fact triples for this run")
    args = parser.parse_args()
    try:
        document = fields(load(args.source), ["program", "request"], ["facts"])
        image = initial_checkpoint(document["program"], document["request"])
        if args.checkpoint is not None:
            saved = load(args.checkpoint)
            saved = saved.get("checkpoint", saved) if isinstance(saved, dict) else saved
            fields(saved, ["code", "pc", "history", "path"])
            if saved["code"] != image["code"] or saved["history"][-1:] != image["history"]:
                raise ValueError("checkpoint belongs to another source or request")
            image = saved
        if args.compile:
            result = image
        else:
            facts = load(args.facts) if args.facts else document.get("facts", [])
            result = execute(image, facts, len(image["code"]) if args.fuel is None else args.fuel)
    except (KeyError, TypeError, ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot run conversion script: {exc}\n")
    print(json_words.dumps(result, indent=2))
    return 1 if result.get("status") in ("missing-cut", "refused") else 0


if __name__ == "__main__":
    raise SystemExit(main())
