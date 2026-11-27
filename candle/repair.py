#!/usr/bin/env python3
"""Replay a data-only finite fiber repair certificate in the Candle HOL kernel.

The instance takes targets and missing as semantic five-field keys, and
statements as eight-field custodian rows. It proves the exact *set* of missing
keys and the conditional sufficiency of supplying their evidence. The first
three fields of custodian rows identify deliveries and are erased by this law.
The receiver establishes the custody and historical meaning of those rows.
This finite Candle profile encodes keys directly in HOL. It replays no HOL4
theory export and gives the caller no arbitrary-ML interface.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from .check import CONTEXT, PRELUDE_CONTEXT, event_bytes, prelude
else:
    from check import CONTEXT, PRELUDE_CONTEXT, event_bytes, prelude

# Structural profile limits bound the size of the finite HOL goal itself.
MAX_ROWS = 64
MAX_FIELD_BITS = 64
MAX_COMPARISON_BITS = 16384


def rows(value, arity):
    if not isinstance(value, list) or len(value) > MAX_ROWS:
        raise ValueError(f"expected up to {MAX_ROWS} rows")
    for row in value:
        if (not isinstance(row, list) or len(row) != arity
                or any(type(n) is not int or n < 0 or n.bit_length() > MAX_FIELD_BITS for n in row)):
            raise ValueError(f"expected rows of {arity} unsigned {MAX_FIELD_BITS}-bit numbers")
    return [tuple(row) for row in value]


def recipe(data):
    if not isinstance(data, dict) or set(data) != {"targets", "statements", "missing"}:
        raise ValueError("expected targets, statements and missing")
    targets = rows(data["targets"], 5)
    known = [row[3:] for row in rows(data["statements"], 8)]
    missing = rows(data["missing"], 5)
    if len(set(missing)) != len(missing):
        raise ValueError("this profile takes each claimed residual key once")
    all_keys = sorted(set(targets + known + missing))
    # Field widths are per request and use big-endian, zero-extended bits. All
    # three sets share the same encoder, including the empty and zero cases.
    widths = [max([1] + [row[i].bit_length() for row in all_keys]) for i in range(5)]
    comparisons = len(targets) * (len(known) + len(missing)) + len(missing) * (len(targets) + len(known))
    if sum(widths) * comparisons > MAX_COMPARISON_BITS:
        raise ValueError("finite proof exceeds comparison-bit budget")

    def bitrow(row):
        words = []
        for n, width in zip(row, widths):
            bits = format(n, f"0{width}b")
            words.append("[" + ";".join("`T`" if bit == "1" else "`F`" for bit in bits) + "]")
        return "[" + ";".join(words) + "]"

    # Never interpolate strings supplied by the requesting resident into ML.
    decls = [f"let repair_key_{i} = {bitrow(k)};;" for i, k in enumerate(all_keys)]
    names = {k: f"repair_key_{i}" for i, k in enumerate(all_keys)}
    def keylist(values):
        return "[" + ";".join(names[k] for k in values) + "]"
    decls.extend([f"let repair_targets = {keylist(targets)};;",
                  f"let repair_known = {keylist(known)};;",
                  f"let repair_missing = {keylist(missing)};;",
                  f"let repair_shape = {bitrow([0]*5)};;"])
    return widths, "\n".join(decls) + "\n" + PROOF


PROOF = r"""
let repair_conj l = if l = [] then `T` else list_mk_conj l;;
let repair_disj l = if l = [] then `F` else list_mk_disj l;;
(* One closed Church tuple per field. Its type retains that field's width, so
   even concatenations with the same bits at different boundaries are distinct. *)
let repair_word bits =
  let pick = mk_var("pick",itlist (fun bit ty -> mk_fun_ty bool_ty ty) bits bool_ty) in
  mk_abs(pick,list_mk_comb(pick,bits));;
let repair_pred = mk_var("claim",itlist (fun word ty -> mk_fun_ty (type_of (repair_word word)) ty)
                                        repair_shape bool_ty);;
let repair_equal a b = repair_conj (map2 (curry mk_eq) (flat a) (flat b));;
let repair_member a xs = repair_disj (map (repair_equal a) xs);;
(* The three finite inclusions together assert M = Targets minus Known. *)
let repair_exact = repair_conj
  (map (fun a -> repair_member a (repair_known @ repair_missing)) repair_targets @
   map (fun a -> repair_member a repair_targets) repair_missing @
   map (fun a -> mk_neg (repair_member a repair_known)) repair_missing);;
let repair_claim xs = repair_conj (map (fun x -> list_mk_comb(repair_pred,map repair_word x)) xs);;
let repair_held = repair_claim repair_known;;
let repair_all = repair_claim repair_targets;;
let repair_due = repair_claim repair_missing;;
let repair_conditional = mk_forall(repair_pred,mk_imp(repair_held,mk_eq(repair_all,repair_due)));;
let REPAIR_INSTANCE = prove (mk_conj(repair_exact,repair_conditional),
  CONJ_TAC THENL [REWRITE_TAC []; GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN EQ_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN REPEAT CONJ_TAC THEN ASM_REWRITE_TAC []]);;
let () = Kernel.print_thm REPAIR_INSTANCE;;
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path, help="JSON repair request")
    ap.add_argument("--candle-root", type=Path, default=Path(os.environ.get(
        "CANDLE_ROOT", Path.home() / "dev/candle")))
    ap.add_argument("--save-event", type=Path, help="write the exact kernel sequent and context")
    ap.add_argument("--log", type=Path, help="retain the prover transcript")
    # The runner (e.g. docker run) is local configuration and not part of the data.
    argspec, command = _split_args(sys.argv[1:])
    args = ap.parse_args(argspec)
    try:
        if args.input.stat().st_size > 262144:
            raise ValueError("input exceeds 256 KiB")
        widths, proof = recipe(json.loads(args.input.read_text()))
        root = args.candle_root.resolve()
        result = subprocess.run(command or ["stdbuf", "-oL", "./cake", "--candle"],
                                cwd=None if command else root / "candle/build",
                                input=prelude(root) + proof, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if args.log:
            args.log.write_text(result.stdout)
        diagnostics = re.findall(r"EXCEPTION:[^\n]*|(?:Type|Parse) error[^\n]*|^#?\s*ERROR:[^\n]*",
                                 result.stdout, re.I | re.M)
        if result.returncode or diagnostics:
            raise ValueError(f"prover exited {result.returncode}, diagnostics {diagnostics}")
        event = event_bytes(result.stdout)
        context_hash = hashlib.sha256(event.split(CONTEXT.encode(), 1)[1]).hexdigest()
        if context_hash != PRELUDE_CONTEXT:
            raise ValueError("kernel definition context differs from pinned replay prelude")
        if args.save_event:
            args.save_event.write_bytes(event)
        print(json.dumps({"profile": "finite-fiber-repair-v1", "field_widths": widths,
                          "event_sha256": hashlib.sha256(event).hexdigest()}))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Candle repair rejected: {exc}")


def _split_args(argv):
    if "--" in argv:
        i = argv.index("--")
        return argv[:i], argv[i+1:]
    return argv, []


if __name__ == "__main__":
    main()
