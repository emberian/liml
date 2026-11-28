"""Open an ordinary request or method read and carry its branch history to another vat."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

from calculus.generative_frame import ROOT, compute_words, read_words, write_words
from calculus.notation import fields, nat, sequence
from runtime.language import NativeKernel, decimal_integer


def rows(values):
    """Length-prefixed triples shared by declarations, events and current grants."""
    return [len(values), *(nat(n) for row in values for n in sequence(row, "row", 3))]


def initial_image(code, cut):
    scope = fields(json.loads(cut.read_text(encoding="utf-8"), parse_int=decimal_integer),
                   ("home", "declarations"))
    declarations = rows(sequence(scope["declarations"], "declarations"))
    return [nat(scope["home"]), *declarations, 0, len(code), *code]


def history_debts(kernel, offer, grants):
    if len(offer) <= 5 or offer[0] not in (6, 7):
        return [0]
    body = offer[5:]
    current = rows(grants)
    quoted = kernel.packet([6, *current, *body])
    if quoted == [0]:
        return quoted
    if len(quoted) < 2 or quoted[0] != 9 or len(quoted) != 2 + 3 * quoted[1]:
        raise RuntimeError("unexpected branch history quote")
    # The quote consumes a bare image. Reconstruct its expected status header
    # under the hypothetical completed table before reporting a held offer's
    # debts. Dispatch always uses only the caller's actual grants.
    complete = [current[0] + quoted[1], *current[1:], *quoted[2:]]
    replay = kernel.packet([4, *complete, *body])
    return quoted if replay == offer else [0]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    phases = parser.add_subparsers(dest="op", required=True)
    for op, what, label in (
        ("export", "normalize a checked Agda source symbol into a portable word image", "SOURCE"),
        ("open", "type-check the program and issue its first ordinary request", "SOURCE"),
        ("reply", "supply an independent ordinary warrant and run to the next stop", "OFFER"),
        ("read", "authorize the pending method read at the receiving cut", "OFFER"),
        ("history-debts", "quote the exact missing grants previously used by a held offer", "OFFER"),
    ):
        phase = phases.add_parser(op, help=what)
        phase.add_argument("source", type=Path, metavar=label)
        phase.add_argument("-o", "--output", type=Path, help="write the successful result here (default stdout)")
        if op in ("export", "open"):
            if op == "export":
                phase.add_argument("symbol", help="closed List Nat symbol")
            else:
                phase.add_argument("cut", type=Path, help="JSON home and oldest-first declaration rows")
                phase.add_argument("--symbol", help="export this checked Agda symbol before opening (default: JSON words)")
            phase.add_argument("--agda", help="Agda executable (default AGDA or agda)")
            phase.add_argument("--cubical-dir", type=Path, help="cubical-0.9 sources (default CUBICAL_DIR or registry)")
            phase.add_argument("-I", "--include-dir", type=Path, action="append", default=[], help="Agda module root")
        if op != "export":
            phase.add_argument("--grant", type=decimal_integer, nargs=3, metavar=("PHYSICAL", "KEY", "WARRANT"),
                               action="append", default=[], help="current permission for a read (repeatable)")
            phase.add_argument("--worker", help="CakeML worker (default LIML_GENERATIVE_WORKER or bundled)")
        if op == "reply":
            phase.add_argument("warrant", type=decimal_integer, help="warrant in the independent reply family")
    args = parser.parse_args(argv)
    try:
        if getattr(args, "symbol", None):
            source = compute_words(args.source, args.symbol, agda=args.agda, cubical_dir=args.cubical_dir,
                                   include_dirs=tuple(args.include_dir))
        else:
            source = read_words(args.source)
        if args.op == "export":
            write_words(source, args.output)
            return 0
        kernel = NativeKernel(args.worker or os.environ.get("LIML_GENERATIVE_WORKER")
                              or ROOT / "cake/generativeFrameWorker")
        if args.op == "history-debts":
            result = history_debts(kernel, source, args.grant)
        elif args.op == "open":
            result = kernel.packet([4, *rows(args.grant), *initial_image(source, args.cut)])
        else:
            event = [0, 0, nat(args.warrant)] if args.op == "reply" else [1, 0, 0]
            result = kernel.packet([5, *event, *rows(args.grant), *source])
        if result in ([0], [2]):
            print("invalid image, event or offer" if result == [0] else "a required method grant is missing",
                  file=sys.stderr)
            write_words(result, None)
            return 1
        if args.op != "history-debts" and not (
            (result[0] in (6, 7) and len(result) > 5) or (result[0] == 8 and len(result) == 5)
        ):
            raise RuntimeError("unexpected branch worker response")
        write_words(result, args.output)
        return 0
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
