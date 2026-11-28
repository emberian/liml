"""Compile a closed frame in Cubical Agda and carry its issue receipt between vats."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from calculus import generative_cursor as cursor
from calculus.notation import nat
from runtime.language import NativeKernel, decimal_integer, decimal_text


ROOT = Path(__file__).resolve().parents[1]
# The adapter interpolates qualified ordinary names, never Agda expressions.
# Hyphen supports the authored `open-words` family. Exclude Agda comment syntax.
NAME = re.compile(r"[^\W\d][\w'′]*(?:-[\w'′]+)*")


def qualified_name(name):
    if not all(NAME.fullmatch(part) for part in name.split(".")):
        raise ValueError(f"expected a qualified Agda identifier, got {name!r}")
    return name


def compute_words(source: Path, symbol: str, *, agda: str | None = None,
                  cubical_dir: Path | None = None, include_dirs: tuple[Path, ...] = ()) -> list[int]:
    """Check a closed List Nat export and normalize it using Agda's own evaluator."""
    source = Path(source).resolve(strict=True)
    if source.suffix != ".agda":
        raise ValueError("the source must be an Agda module (.agda)")
    roots = list(dict.fromkeys([*(Path(p).resolve() for p in include_dirs), ROOT / "cubical", source.parent]))
    root = next(p for p in roots if source.is_relative_to(p))
    module = qualified_name(".".join(source.relative_to(root).with_suffix("").parts))
    qualified_name(symbol)

    with tempfile.TemporaryDirectory(prefix="liml-frame-") as scratch:
        scratch = Path(scratch)
        wrapper = scratch / "LimlFrameEvaluator.agda"
        wrapper.write_text(
            "{-# OPTIONS --cubical --safe --guardedness #-}\n"
            "module LimlFrameEvaluator where\n"
            "open import Agda.Builtin.List\n"
            "open import Agda.Builtin.Nat using (Nat)\n"
            "open import Agda.Builtin.String using (String; primStringAppend; primShowNat)\n"
            f"import {module} as Source\n"
            "render : List Nat → String\n"
            'render [] = ""\n'
            'render (n ∷ ns) = primStringAppend (primShowNat n) (primStringAppend " " (render ns))\n'
            "encoded : String\n"
            f"encoded = render Source.{symbol}\n", encoding="utf-8")
        cmd = [agda or os.environ.get("AGDA", "agda"), "--interaction-json", "--no-default-libraries"]
        cubical_dir = cubical_dir or os.environ.get("CUBICAL_DIR")
        if cubical_dir:
            registry = scratch / "libraries"
            registry.write_text(str((Path(cubical_dir) / "cubical.agda-lib").resolve(strict=True)) + "\n",
                                encoding="utf-8")
            cmd.append(f"--library-file={registry}")
        cmd.append("--library=cubical-0.9")
        for directory in (*roots, scratch):
            cmd.extend(["-i", str(directory)])
        filename = json.dumps(str(wrapper), ensure_ascii=False)
        commands = (f"IOTCM {filename} None Direct (Cmd_load {filename} [])\n"
                    f'IOTCM {filename} None Direct (Cmd_compute_toplevel DefaultCompute "encoded")\n')
        proc = subprocess.run(cmd, input=commands, text=True, capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise ValueError(f"Agda exited {proc.returncode}: {(proc.stderr or proc.stdout).strip()}")
    normal = None
    for line in proc.stdout.splitlines():
        line = line.removeprefix("JSON> ").strip()
        if not line:
            continue
        event = json.loads(line)
        info = event.get("info", {})
        if info.get("kind") == "Error":
            detail = info['error'].get('message', info['error'])
            raise ValueError(f"Agda rejected the export: {detail}")
        if info.get("errors") or info.get("visibleGoals") or info.get("invisibleGoals"):
            raise ValueError(f"the Agda export has open goals or errors: {info}")
        if info.get("kind") == "NormalForm":
            normal = info["expr"]
    if normal is None or not re.fullmatch(r'"(?:[0-9]+ )*"', normal):
        raise ValueError("Agda could not reduce the checked export to a closed list of natural numbers")
    return [decimal_integer(n) for n in normal[1:-1].split()]


def read_words(path):
    words = json.loads(path.read_text(encoding="utf-8"), parse_int=decimal_integer)
    if not isinstance(words, list):
        raise ValueError("expected a JSON array of natural numbers")
    return [nat(n) for n in words]


def write_text(encoded, path):
    if path is None:
        sys.stdout.write(encoded)
        return
    # A failed re-export or interrupted delivery must leave the last receipt intact.
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as out:
        try:
            out.write(encoded)
            out.close()
            os.replace(out.name, path)
        finally:
            Path(out.name).unlink(missing_ok=True)


def write_words(words, path):
    write_text("[" + ",".join(map(decimal_text, words)) + "]\n", path)


def run_native(operation, saved, facts, replies, worker):
    visiting = [nat(word) for triple in facts for word in triple]
    if operation == "quote-roster":
        tag = [3, len(replies), *(nat(reply) for reply in replies)]
    elif operation in ("debts", "deliver"):
        tag = [2 if operation == "debts" else 1, nat(replies[0])]
    else:
        tag = [0]
    executable = worker or os.environ.get("LIML_GENERATIVE_WORKER") or ROOT / "cake/generativeFrameWorker"
    result = NativeKernel(executable).packet([*tag, len(facts), *visiting, *saved])
    if result in ([0], [2]):
        return result
    if operation == "quote-roster":
        valid = len(result) >= 2 and result[0] == 5 and len(result) == 2 + 5 * result[1]
    elif operation == "debts":
        valid = len(result) >= 2 and result[0] == 4 and len(result) == 2 + 3 * result[1]
    elif operation in ("issue", "resume"):
        valid = result[0] == 1
    else:
        valid = len(result) == 7 and result[0] == 3
    if not valid:
        raise ValueError("unexpected response from the generative frame worker")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    phases = parser.add_subparsers(dest="command", required=True)
    descriptors = (
        ("export", "SOURCE", "normalize a checked Agda List Nat symbol"),
        ("compile", "SOURCE", "open a JSON source frame in Agda and lower its closed fields"),
        ("park", "SOURCE", "save a key reduction at an authored occurrence, with its residual"),
        ("advance", "CURSOR", "check every saved stop and contract the next addressed redex"),
        ("merge", "LEFT_CURSOR", "join two independent contractions from the same saved history"),
        ("resume", "CURSOR", "check the key reduction, append a clock suffix and issue at the current cut"),
        ("issue", "IMAGE", "check the current facts and save the complete outstanding offer"),
        ("deliver", "OFFER", "reopen an offer with an independently supplied reply and current facts"),
        ("debts", "OFFER", "list outstanding facts for an arriving reply at the current cut"),
        ("quote-roster", "OFFER", "quote shared missing facts across candidate replies and explain each debt"),
    )
    for command, metavar, help_text in descriptors:
        phase = phases.add_parser(command, help=help_text)
        phase.add_argument("source", type=Path, metavar=metavar)
        phase.add_argument("-o", "--output", type=Path, help="write the successful result here (default stdout)")
        if command in ("export", "compile", "park", "advance", "merge", "resume"):
            phase.add_argument("--agda", help="Agda executable (default AGDA or agda)")
            phase.add_argument("--cubical-dir", type=Path, help="cubical-0.9 sources (default CUBICAL_DIR or registry)")
            phase.add_argument("-I", "--include-dir", type=Path, action="append", default=[], help="Agda module root")
        if command in ("compile", "resume", "issue", "deliver", "debts", "quote-roster"):
            phase.add_argument("--fact", type=decimal_integer, nargs=3, metavar=("PORT", "KEY", "TICKET"),
                               action="append", default=[], help="present this fact at the current cut (repeatable)")
        if command in ("resume", "issue", "deliver", "debts", "quote-roster"):
            phase.add_argument("--worker", help="native generativeFrameWorker (default LIML_GENERATIVE_WORKER or bundled)")
        if command == "export":
            phase.add_argument("symbol")
        elif command == "compile":
            phase.add_argument("--projected-source", action="store_true",
                               help="check the source and capture, pay the full receiving cut, then retain their lexical dependencies")
        elif command in ("park", "advance"):
            phase.add_argument("--at", nargs="*", type=decimal_integer, default=[], metavar="CHILD",
                               help="path from the request key root (default root)")
        elif command == "merge":
            phase.add_argument("right_cursor", type=Path, metavar="RIGHT_CURSOR")
            phase.add_argument("--order", choices=("left-first", "right-first", "both"), default="left-first",
                               help="emit a resumable cursor in this order, or a pair with both histories")
        elif command == "resume":
            phase.add_argument("--clock-extension", nargs="+", type=int, choices=(0, 1), metavar="BIT", default=[],
                               help="append these steps to the clock carried by the cursor")
            phase.add_argument("--regraft", type=Path, metavar="TARGET",
                               help="interpret the saved source through a checked substitution into this target cut")
        elif command in ("deliver", "debts"):
            phase.add_argument("--reply", dest="replies", required=True, nargs=1, metavar="TICKET", type=decimal_integer,
                               help="new ticket supplied by the remote vat")
        elif command == "quote-roster":
            phase.add_argument("--replies", nargs="*", type=decimal_integer, default=[], metavar="TICKET",
                               help="candidate arriving tickets (default empty roster)")
    args = parser.parse_args(argv)
    try:
        if hasattr(args, "agda"):
            options = dict(agda=args.agda, cubical_dir=args.cubical_dir, include_dirs=tuple(args.include_dir))
        if args.command == "merge":
            joined = cursor.merge(args.source, args.right_cursor, args.order, options)
            write_text(json.dumps(joined, indent=2, ensure_ascii=False) + "\n", args.output)
            return 0
        if args.command in ("park", "advance"):
            save = cursor.park if args.command == "park" else cursor.advance
            parked = save(args.source, args.at, options)
            write_text(json.dumps(parked, indent=2, ensure_ascii=False) + "\n", args.output)
            return 0
        if args.command == "export":
            result = compute_words(args.source, args.symbol, **options)
        elif args.command == "compile":
            from calculus.generative_source import compile_frame
            if args.fact and not args.projected_source:
                raise ValueError("compile --fact requires --projected-source")
            result = compile_frame(args.source, projection_facts=args.fact if args.projected_source else None, **options)
        else:
            if args.command == "resume":
                saved = cursor.reopen(args.source, args.clock_extension, args.regraft, options)
            else:
                saved = read_words(args.source)
            result = run_native(args.command, saved, args.fact, getattr(args, "replies", ()), args.worker)
            if result in ([0], [2]):
                reason = "malformed image or offer" if result == [0] else "current facts do not pay every obligation"
                print(reason, file=sys.stderr)
                write_words(result, None)
                return 1
        write_words(result, args.output)
        return 0
    except (OSError, RuntimeError, ValueError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
