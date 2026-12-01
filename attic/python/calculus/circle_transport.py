"""Author finite circle transports and run their numeric judgments in CakeML."""
import argparse
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from calculus.check import load
from calculus.notation import fields, nat, sequence
from runtime import json_words
from runtime.language import NativeKernel, decimal_text


def _signed(value):
    if type(value) is not int:
        raise ValueError("expected a signed JSON integer")
    return [0, value] if value >= 0 else [1, -value - 1]


def _path(turns):
    turns = sequence(turns, "path")
    return [len(turns), *(word for value in turns for word in _signed(value))]


def _case(name):
    if name not in ("old", "grown"):
        raise ValueError("case must be 'old' or 'grown'")
    return int(name == "grown")


_OPS = {"degree": 0, "join": 1, "reverse": 2, "apply": 3, "suspend": 4,
        "advance": 5, "losses": 6, "reframe": 7, "extend": 8, "verify": 9}


def _frame(frame):
    fields(frame, ["case", "input", "path", "cut", "trace"])
    return [_case(frame["case"]), *_signed(frame["input"]), *_path(frame["path"]),
            nat(frame["cut"]), *_path(frame["trace"])]


def packet(doc):
    """Elaborate syntax; all bounds, carried traces and transports are checked natively."""
    if not isinstance(doc, dict) or not isinstance(doc.get("op"), str) or doc["op"] not in _OPS:
        raise ValueError("unknown circle transport operation")
    op = doc["op"]
    words = [41, 1, _OPS[op]]
    if op in ("degree", "reverse"):
        fields(doc, ["op", "path"])
        words.extend(_path(doc["path"]))
    elif op == "join":
        fields(doc, ["op", "left", "right"])
        words.extend([*_path(doc["left"]), *_path(doc["right"])])
    elif op in ("apply", "suspend"):
        fields(doc, ["op", "case", "input", "path"] + (["cut"] if op == "suspend" else []))
        words.extend([_case(doc["case"]), *_signed(doc["input"]), *_path(doc["path"])])
        if op == "suspend":
            words.append(nat(doc["cut"]))
    else:
        extra = {"advance": ["cut"], "losses": ["case", "modulus", "cuts"],
                 "reframe": ["case", "cut"], "extend": ["case", "extra"], "verify": []}
        fields(doc, ["op", "frame", *extra[op]])
        words.extend(_frame(doc["frame"]))
        if "case" in doc:
            words.append(_case(doc["case"]))
        if op in ("advance", "reframe"):
            words.append(nat(doc["cut"]))
        elif op == "extend":
            words.extend(_path(doc["extra"]))
        elif op == "losses":
            cuts = sequence(doc["cuts"], "observed cuts")
            words.extend([nat(doc["modulus"]), len(cuts), *map(nat, cuts)])
    return words


class _Reply:
    """Consume length-framed result words, including a mobile cut with both tapes."""
    def __init__(self, words):
        self.words = words
        self.index = 0

    def word(self):
        if self.index >= len(self.words):
            raise RuntimeError("truncated circle transport reply")
        value = self.words[self.index]
        self.index += 1
        return value

    def signed(self):
        tag, n = self.word(), self.word()
        if tag not in (0, 1):
            raise RuntimeError("unknown signed word in circle transport reply")
        return n if tag == 0 else -n - 1

    def path(self):
        return [self.signed() for _ in range(self.word())]

    def frame(self):
        case = self.word()
        if case not in (0, 1):
            raise RuntimeError("unknown fiber case in circle transport reply")
        return {"case": "old" if case == 0 else "grown", "input": self.signed(),
                "path": self.path(), "cut": self.word(), "trace": self.path()}


def verdict(op, reply):
    if not isinstance(op, str) or op not in _OPS:
        raise ValueError("unknown circle transport operation")
    if reply == [0]:
        return {"accepted": False}
    if not reply or reply[0] != 1:
        raise RuntimeError("circleTransportWorker rejected the packet format or service version")
    data = _Reply(reply[1:])
    result = {"accepted": True}
    if op in ("degree", "apply"):
        result["degree" if op == "degree" else "value"] = data.signed()
    elif op in ("join", "reverse"):
        result["path"] = data.path()
    elif op in ("suspend", "advance", "reframe", "extend"):
        result["frame"] = data.frame()
    elif op == "losses":
        result["losses"] = [data.word() for _ in range(data.word())]
    if data.index != len(data.words):
        raise RuntimeError("trailing words in circle transport reply")
    return result


def check(doc, executable=None):
    command = executable or os.environ.get("CIRCLE_TRANSPORT_WORKER") or ROOT / "cake" / "circleTransportWorker"
    reply = NativeKernel(command).packet(packet(doc))
    return verdict(doc["op"], reply)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter, epilog="""Each JSON object has an op and the fields listed here.

  degree, reverse    path
  join               left, right
  apply              case, input, path
  suspend            case, input, path, cut
  advance            frame, cut
  reframe            frame, case, cut
  extend             frame, case, extra
  losses             frame, case, modulus, cuts
  verify             frame

A path is an ordered list of signed integer turns. A case is "old" or "grown".
A cut counts consumed turns from the start. A frame stores case, input, path,
cut and the ticket after each consumed turn in trace. verify replays those
numbers. The originating vat separately governs use of an accepted frame.
losses lists the requested cuts whose original and receiving tickets differ
modulo modulus. Use modulus 0 for exact equality.""")
    parser.add_argument("file", type=Path, help="authored JSON judgment, or - for stdin")
    parser.add_argument("--packet", action="store_true", help="print its canonical natural-word input")
    args = parser.parse_args()
    try:
        doc = load(Path("/dev/stdin") if args.file == Path("-") else args.file)
        if args.packet:
            print(" ".join(map(decimal_text, packet(doc))))
        else:
            print(json_words.dumps(check(doc), indent=2))
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(2, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
