#!/usr/bin/env python3
"""Check the carry counterexample in a fresh Candle process on Linux."""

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
FINAL_UPDATE = "(NewType fun 2)"
EVENT_SHA256 = "223ae0fe272c721654a33fd13a7e5952a2e8686991aeb0e0b19c657d6ca5431f"


def replay_input(root):
    """Use the exact upstream prelude through the last library we need."""
    lib = subprocess.check_output(
        ["git", "-C", str(root), "show", f"{SOURCE}:hol_lib.ml"], text=True
    ).splitlines()
    end = next(i for i, line in enumerate(lib) if line.startswith('loads "theorems.ml";;'))
    proofs = Path(__file__).with_name("Carry.ml").read_text()
    # Candle reports failed top-level phrases and continues. Require that exact
    # failure on the equality whose negation the positive proof has just established.
    return "\n".join([
        'loads "hol_loader.ml";;', *lib[:end + 1], proofs,
        'let vat_false_merge = prove (rand (concl VAT_DISTINCT_FIRST_AFTER), REFL_TAC);;',
        f'let () = Kernel.print_thm (end_itlist CONJ [{"; ".join(THEOREMS)}]);;',
    ]) + "\n"


def checked_event(log):
    errors = re.findall(r'EXCEPTION:[^\n]*|(?:Type|Parse) error[^\n]*', log, re.I)
    if errors != ['EXCEPTION: Failure "REFL_TAC"']:
        raise ValueError(f"unexpected prover diagnostics: {errors}")
    for name in THEOREMS:
        if not re.search(rf'\bval {name} = \|-', log):
            raise ValueError(f"missing theorem {name}")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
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
    result = subprocess.run(command, input=replay_input(root), text=True, cwd=cwd,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if args.log:
        args.log.write_text(result.stdout)
    if result.returncode:
        sys.exit(result.stdout[-1500:] + f"\nCandle exited with status {result.returncode}")
    try:
        event = checked_event(result.stdout)
        digest = hashlib.sha256(event).hexdigest()
        if digest != EVENT_SHA256:
            raise ValueError(f"expected event {EVENT_SHA256}, got {digest}")
    except ValueError as exc:
        sys.exit(f"Candle check failed: {exc}. Use --log FILE to keep the transcript.")
    if args.save_event:
        args.save_event.write_bytes(event)
    print(f"Candle verified {len(THEOREMS)} claims and rejected the false path equality.")
    print(f"Kernel sequent and definition context SHA-256 {digest}")


if __name__ == "__main__":
    main()
