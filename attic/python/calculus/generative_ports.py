"""Issue a saved frame across a finite port extension and deliver an independent reply."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import sys

from calculus.generative_branch import rows
from calculus.generative_frame import ROOT, read_words, write_text, write_words
from calculus.notation import nat
from runtime import json_words
from runtime.language import NativeKernel, decimal_integer


def descriptor(home, injection, old_clock, grown_clock):
    words = [nat(home)]
    for row in (injection, old_clock, grown_clock):
        words.extend([len(row), *(nat(n) for n in row)])
    return words


def report(words):
    """The optional old ticket describes the home return before callback execution."""
    fresh = len(words) == 7 and words[-1] == 0
    surviving = len(words) == 8 and words[-2] == 1
    if not (fresh or surviving) or words[0] != 11:
        raise ValueError("unexpected port delivery response")
    _, key, destination, arriving, returned, output, tag, *old = words
    return {"key": key, "destination": destination, "arriving": arriving,
            "returned": returned, "callback": output, "old_ticket": old[0] if tag else None}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    phases = parser.add_subparsers(dest="command", required=True)
    issue = phases.add_parser("issue", help="open a compiled source image under a finite clock extension")
    issue.add_argument("input", type=Path, metavar="IMAGE")
    issue.add_argument("--home", type=decimal_integer, required=True, help="old home address")
    issue.add_argument("--injection", type=decimal_integer, nargs="+", required=True,
                       metavar="ADDRESS", help="grown address of each old address in order")
    issue.add_argument("--old-clock", type=decimal_integer, nargs="+", required=True,
                       metavar="ADDRESS", help="old permutation in image order")
    issue.add_argument("--grown-clock", type=decimal_integer, nargs="+", required=True,
                       metavar="ADDRESS", help="grown permutation in image order")
    deliver = phases.add_parser("deliver", help="reopen an issued offer against the current grants")
    deliver.add_argument("input", type=Path, metavar="OFFER")
    deliver.add_argument("reply", type=decimal_integer, help="independent arrival ticket in the grown chart")
    for phase in (issue, deliver):
        phase.add_argument("--grant", type=decimal_integer, nargs=3, action="append", default=[],
                           metavar=("PORT", "KEY", "TICKET"), help="current grown-chart grant (repeatable)")
        phase.add_argument("--worker", help="CakeML worker (default LIML_GENERATIVE_WORKER or bundled)")
        phase.add_argument("-o", "--output", type=Path, help="write a successful response here (default stdout)")
    args = parser.parse_args(argv)
    try:
        saved = read_words(args.input)
        facts = rows(args.grant)
        if args.command == "issue":
            data = descriptor(args.home, args.injection, args.old_clock, args.grown_clock)
            packet = [9, 0, *facts, *data, *saved]
        else:
            packet = [9, 1, nat(args.reply), *facts, *saved]
        kernel = NativeKernel(args.worker or os.environ.get("LIML_GENERATIVE_WORKER")
                              or ROOT / "cake/generativeFrameWorker")
        words = kernel.packet(packet)
        if words in ([0], [2]):
            print("invalid port extension, source image or saved offer" if words == [0]
                  else "a required grant is missing at this cut", file=sys.stderr)
            write_words(words, None)
            return 1
        if args.command == "issue":
            if len(words) < 2 or words[0] != 10:
                raise ValueError("unexpected port issue response")
            write_words(words, args.output)
        else:
            write_text(json_words.dumps(report(words)) + "\n", args.output)
        return 0
    except (OSError, RuntimeError, ValueError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
