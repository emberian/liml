"""Submit an authored clock-proof transformer or compare two resulting regrafts."""
import argparse
from pathlib import Path

from cake.word_worker import WordWorker
from calculus.check import load
from calculus.notation import fields
from runtime import json_words


def program_words(program):
    """Prefix traversal in the order consumed by the certified parser."""
    pending = [program]
    words = []
    while pending:
        node = pending.pop()
        if node == "incoming":
            words.append(0)
        elif node == "stay":
            words.append(1)
        elif isinstance(node, list) and len(node) == 2 and node[0] == "reverse":
            words.append(2)
            pending.append(node[1])
        elif isinstance(node, list) and len(node) == 3 and node[0] == "then":
            words.append(3)
            pending.extend((node[2], node[1]))
        else:
            raise ValueError('expected "incoming", "stay", ["reverse", p], or ["then", p, q]')
    return words


def encode_signed(value):
    if type(value) is not int:
        raise ValueError("the incoming winding must be a signed integer")
    return 2 * value if value >= 0 else -2 * value - 1


def decode_signed(word):
    return -(word // 2) - 1 if word % 2 else word // 2


def chart_words(program):
    """Encode an editor operating in a measured pointed-circle chart."""
    pending = [program]
    words = []
    while pending:
        node = pending.pop()
        if not isinstance(node, list) or not node:
            raise ValueError("expected a chart program")
        operation = node[0]
        if operation == "linear" and len(node) == 2:
            nested = program_words(node[1])
            words.extend((0, len(nested), *nested))
        elif operation == "set" and len(node) == 2:
            words.extend((1, encode_signed(node[1])))
        elif operation == "at" and len(node) == 4:
            words.extend((2, natural(node[1], "chart magnitude")))
            pending.extend((node[3], node[2]))
        elif operation == "compose" and len(node) == 3:
            words.append(3)
            pending.extend((node[2], node[1]))
        else:
            raise ValueError("expected a linear, set, at, or compose chart editor")
    return words


def natural(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a natural number")
    return value


def operand(document, encode):
    fields(document, ["program", "winding"])
    program = encode(document["program"])
    return [len(program), *program, encode_signed(document["winding"])]


def packet(document):
    op = document.get("op") if isinstance(document, dict) else None
    if op in ("run", "chart-run"):
        fields(document, ["op", "program", "winding"])
        chart = op == "chart-run"
        args = {"program": document["program"], "winding": document["winding"]}
        return [2 if chart else 0, *operand(args, chart_words if chart else program_words)]
    if op in ("compare", "chart-compare"):
        fields(document, ["op", "left", "right"])
        chart = op == "chart-compare"
        encode = chart_words if chart else program_words
        return [3 if chart else 1, *operand(document["left"], encode), *operand(document["right"], encode)]
    if op == "chart-agreement":
        fields(document, ["op", "left", "right"])
        left = chart_words(document["left"])
        right = chart_words(document["right"])
        return [5, len(left), *left, len(right), *right]
    if op == "change-cut":
        fields(document, ["op", "program", "source_modulus", "target_modulus"])
        program = program_words(document["program"])
        return [4, len(program), *program, natural(document["source_modulus"], "source modulus"),
                natural(document["target_modulus"], "target modulus")]
    raise ValueError("expected run, compare, chart-run, chart-compare, change-cut, or chart-agreement")


def check(words, executable=None):
    with WordWorker("clockProofTransformerWorker", "CLOCK_PROOF_TRANSFORMER_WORKER", [42, 1],
                    executable) as worker:
        reply = worker.exchange(words)
    if reply == [0]:
        raise ValueError("the native checker rejected the clock-proof packet")
    if any(word < 0 for word in reply):
        raise RuntimeError("negative response word")
    if words[:1] == [0] and len(reply) == 3 and reply[0] == 1:
        return {"degree": decode_signed(reply[1]), "winding": decode_signed(reply[2])}
    if words[:1] == [2] and len(reply) == 2 and reply[0] == 3:
        return {"winding": decode_signed(reply[1])}
    if (len(reply) == 5 and ((words[:1] == [1] and reply[0] == 2)
                            or (words[:1] == [3] and reply[0] == 4))
            and reply[3] in (0, 1) and reply[4] in (0, 1)):
        return {"left_winding": decode_signed(reply[1]), "right_winding": decode_signed(reply[2]),
                "whole_resident": bool(reply[3]), "projected_reply": bool(reply[4])}
    if words[:1] == [4] and len(reply) == 9 and reply[0] == 5 and reply[2] in (0, 1):
        return {"degree": decode_signed(reply[1]), "preserves_all": bool(reply[2]),
                "source_windings": [decode_signed(n) for n in reply[3:5]],
                "source_claim_keys": reply[5:7], "target_claim_keys": reply[7:9]}
    if words[:1] == [5]:
        if reply == [6, 1]:
            return {"all_inputs": True}
        if len(reply) == 5 and reply[:2] == [6, 0] and reply[2] > 0:
            return {"all_inputs": False, "least_positive_winding": reply[2],
                    "left_winding": decode_signed(reply[3]), "right_winding": decode_signed(reply[4])}
    raise RuntimeError("unexpected clock-proof response")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="JSON program, - for stdin, or a safe Agda module")
    parser.add_argument("--symbol", help="a closed Agda export of the input word list")
    parser.add_argument("--packet", action="store_true", help="show the input words for an independent receiver")
    args = parser.parse_args()
    try:
        if args.source.suffix == ".agda":
            if not args.symbol:
                parser.error("an Agda module needs --symbol")
            from calculus.generative_frame import compute_words
            words = compute_words(args.source, args.symbol)
        else:
            if args.symbol:
                parser.error("--symbol applies to an Agda module")
            words = packet(load(Path("/dev/stdin") if args.source == Path("-") else args.source))
        result = words if args.packet else check(words)
        print(json_words.dumps(result))
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    main()
