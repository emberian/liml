#!/usr/bin/env python3
"""Replay the selected foundation laws in a fresh Candle process on Linux."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

SOURCE = "bc9fdcf897ff93d921d095f10f11048be35ef493"
THEOREMS = (
    "VAT_CARRY_COMPOSE", "VAT_PARTIAL_CARRY_FACTOR", "VAT_ADDRESS_TABLE",
    "VAT_SAME_RESTRICTION", "VAT_FIRST_AFTER", "VAT_DISTINCT_FIRST_AFTER",
)
EVENT_START = "# The following is a theorem of higher-order logic\n\n"
CONTEXT = "\n# which is proved in the following context\n"
PRELUDE_CONTEXT = "f0d85b693686b3b8b0a40a1011800e818a732d6b777445a72b7dc7440b09acbe"
FINAL_UPDATE = "(NewType fun 2)"
EVENT_SHA256 = "223ae0fe272c721654a33fd13a7e5952a2e8686991aeb0e0b19c657d6ca5431f"
FOL_THEOREMS = (
    "FOL_EXACT_RESIDUAL", "FOL_RETAINED_WITNESS", "FOL_ALL_OBSERVERS",
    "FOL_REVOKED_REGRAFT", "FOL_BIRTH_COUNTEREXAMPLE",
)
FOL_SHA256 = "f28b43c58d6df4a706697eab6a0a2b6a454439394d144a2dba2c51d04e6ee3c7"


def prelude(root):
    """Use the exact upstream prelude through the last library we need."""
    lib = subprocess.check_output(
        ["git", "-C", str(root), "show", f"{SOURCE}:hol_lib.ml"], text=True
    ).splitlines()
    end = next(i for i, line in enumerate(lib) if line.startswith('loads "theorems.ml";;'))
    return "\n".join(['loads "hol_loader.ml";;', *lib[:end + 1]]) + "\n"


def replay_input(root, profile="carry"):
    if profile == "carry":
        filename, claims = "Carry.ml", THEOREMS
        false_equality = 'rand (concl VAT_DISTINCT_FIRST_AFTER)'
    else:
        filename, claims = "Foliation.ml", FOL_THEOREMS
        false_equality = '`fol_all (\\x:bool. T) (\\x. x) = T`'
    proofs = Path(__file__).with_name(filename).read_text()
    # Candle reports failed top-level phrases and continues. Require that exact
    # negative control along with the named positive theorems.
    return "\n".join([
        prelude(root), proofs,
        f'let false_equality = prove ({false_equality}, REFL_TAC);;',
        f'let () = Kernel.print_thm (end_itlist CONJ [{"; ".join(claims)}]);;',
    ]) + "\n"


def event_bytes(log):
    if log.count(EVENT_START) != 1:
        raise ValueError("expected one Kernel.print_thm event")
    _, _, body = log.partition(EVENT_START)
    sequent, marker, ctx = body.partition(CONTEXT)
    if not sequent.startswith("(Sequent ()\n") or not marker:
        raise ValueError("expected a closed sequent with its definition context")
    updates, marker, _ = ctx.partition(FINAL_UPDATE)
    if not marker or "(NewAxiom" in updates:
        raise ValueError("missing initial context or unexpected axiom update")
    event = EVENT_START + sequent + CONTEXT + updates + FINAL_UPDATE
    return event.encode()


def checked_event(log, claims=THEOREMS):
    errors = re.findall(r'EXCEPTION:[^\n]*|(?:Type|Parse) error[^\n]*', log, re.I)
    if errors != ['EXCEPTION: Failure "REFL_TAC"']:
        raise ValueError(f"unexpected prover diagnostics: {errors}")
    for name in claims:
        if not re.search(rf'\bval {name} = \|-', log):
            raise ValueError(f"missing theorem {name}")
    return event_bytes(log)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("carry", "foliation"), default="carry")
    parser.add_argument("--candle-root", type=Path, default=Path(
        os.environ.get("CANDLE_ROOT", Path.home() / "dev/candle")))
    parser.add_argument("--save-event", type=Path, help="write the kernel sequent and context")
    parser.add_argument("--log", type=Path, help="retain the complete prover transcript")
    parser.add_argument("command", nargs=argparse.REMAINDER,
                        help="optional runner after -- (must read ML from stdin)")
    args = parser.parse_args()
    root = args.candle_root.resolve()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    cwd = None
    if not command:
        cwd = root / "candle/build"
        command = ["stdbuf", "-oL", "./cake", "--candle"]
    result = subprocess.run(command, input=replay_input(root, args.profile), text=True, cwd=cwd,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if args.log:
        args.log.write_text(result.stdout)
    if result.returncode:
        sys.exit(result.stdout[-1500:] + f"\nCandle exited with status {result.returncode}")
    try:
        claims = THEOREMS if args.profile == "carry" else FOL_THEOREMS
        expected = EVENT_SHA256 if args.profile == "carry" else FOL_SHA256
        event = checked_event(result.stdout, claims)
        digest = hashlib.sha256(event).hexdigest()
        if digest != expected:
            raise ValueError(f"expected event {expected}, got {digest}")
    except ValueError as exc:
        sys.exit(f"Candle check failed: {exc}. Use --log FILE to keep the transcript.")
    if args.save_event:
        args.save_event.write_bytes(event)
    print(f"Candle verified {len(claims)} {args.profile} claims and rejected the false equality.")
    print(f"Kernel sequent and definition context SHA-256 {digest}")


if __name__ == "__main__":
    main()
