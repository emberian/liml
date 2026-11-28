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


def operand(document):
    fields(document, ["program", "winding"])
    program = program_words(document["program"])
    return [len(program), *program, encode_signed(document["winding"])]


def packet(document):
    if isinstance(document, dict) and document.get("op") == "run":
        fields(document, ["op", "program", "winding"])
        return [0, *operand({"program": document["program"], "winding": document["winding"]})]
    if isinstance(document, dict) and document.get("op") == "compare":
        fields(document, ["op", "left", "right"])
        return [1, *operand(document["left"]), *operand(document["right"])]
    raise ValueError('expected a "run" or "compare" document')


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
    if (words[:1] == [1] and len(reply) == 5 and reply[0] == 2
            and reply[3] in (0, 1) and reply[4] in (0, 1)):
        return {"left_winding": decode_signed(reply[1]), "right_winding": decode_signed(reply[2]),
                "whole_resident": bool(reply[3]), "projected_reply": bool(reply[4])}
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
