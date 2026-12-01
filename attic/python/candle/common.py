"""Replay a finite proof that one chosen witness works throughout a current view.

The prover supplies an index into each case's public acceptance table. The
owner reconstructs the scope and tables locally and checks those exact proof
steps with Candle. Both sides export the same closed, scoped theorem.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess

from .check import CONTEXT, EVENT_START, PRELUDE_CONTEXT, event_bytes, prelude


PROFILE = "common-witness-v1"
MAX_CASES = 64
MAX_SCOPE_WORDS = 512
MAX_OPTIONS = 64
MAX_TERM_BITS = 16384
# A portable transport can carry one full historical receipt per target row.
MAX_RECEIPT_BYTES = 8 * 1024 * 1024


def _nat(n):
    return type(n) is int and 0 <= n < (1 << 64)


def validate_claim(scope, cases):
    """Validate the finite profile's data language before generating any HOL terms."""
    if (not isinstance(scope, list) or not 0 < len(scope) <= MAX_SCOPE_WORDS
            or not all(_nat(n) for n in scope)):
        raise ValueError("witness proof needs a bounded, nonempty scope of naturals")
    if not isinstance(cases, list) or len(cases) > MAX_CASES:
        raise ValueError("witness proof needs a finite case table")
    size = sum(max(1, n.bit_length()) for n in scope)
    seen = set()
    for row in cases:
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError("a witness case must give an event ID and alternatives")
        event, options = row
        if not _nat(event) or event in seen:
            raise ValueError("witness case IDs must be distinct naturals")
        seen.add(event)
        if (not isinstance(options, list) or len(options) > MAX_OPTIONS
                or not all(_nat(n) for n in options)):
            raise ValueError("a case must have a bounded list of natural alternatives")
        size += sum(max(1, n.bit_length()) + max(1, event.bit_length()) for n in options)
    if size > MAX_TERM_BITS:
        raise ValueError("witness theorem exceeds the finite profile size limit")


def _docker_tree():
    explicit = os.environ.get("CANDLE_DOCKER_TREE")
    if explicit:
        return Path(explicit).resolve()
    bundled = Path(__file__).resolve().parents[1] / "build/candle-docker"
    if not os.environ.get("CANDLE_ROOT") and (bundled / "candle/build/cake").is_file():
        return bundled.resolve()
    return None


def configured():
    """Whether this custodian has a locally configured prover backend."""
    if _docker_tree() or os.environ.get("CANDLE_RUNNER"):
        return True
    root = Path(os.environ.get("CANDLE_ROOT", Path.home() / "dev/candle"))
    return (platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
            and os.access(root / "candle/build/cake", os.X_OK))


def _backend(root):
    runner = os.environ.get("CANDLE_RUNNER")
    if runner:
        command = json.loads(runner)
        if not isinstance(command, list) or not command or not all(
                isinstance(part, str) and part for part in command):
            raise ValueError("CANDLE_RUNNER must be a JSON argument vector")
        return command, None
    tree = _docker_tree()
    if tree:
        command = ["docker", "run", "--rm", "-i", "--pull=never", "--platform=linux/amd64",
                   "--network=none", "--read-only", "-v", f"{tree}:/candle:ro",
                   "-w", "/candle/candle/build", "debian:bookworm-slim",
                   "stdbuf", "-oL", "./cake", "--candle"]
        return command, None
    if not configured():
        raise ValueError("no Candle witness verifier configured")
    return ["stdbuf", "-oL", "./cake", "--candle"], root / "candle/build"


# The two bit constructors, a list constructor, and their seeds are bound
# in the actual kernel sequent. This represents all scope words injectively
# in its syntax and keeps adjacent numeric fields distinct. Binder names do
# not carry any part of a cut identifier. Beta specialization records the
# complete scope once, even when many cases mention it in their judgments.
_TERMS = r"""
let wit_type = mk_vartype "S";;
let wit_null = mk_var("end_word",wit_type);;
let wit_zero = mk_var("bit0",mk_fun_ty wit_type wit_type);;
let wit_one = mk_var("bit1",mk_fun_ty wit_type wit_type);;
let wit_nil = mk_var("nil",wit_type);;
let wit_cons = mk_var("cons",mk_fun_ty wit_type (mk_fun_ty wit_type wit_type));;
let wit_pred = mk_var("accepted",mk_fun_ty wit_type
    (mk_fun_ty wit_type (mk_fun_ty wit_type bool_ty)));;
let wit_ctx = mk_var("view",wit_type);;
let wit_word = itlist (fun b tail -> mk_comb((if b then wit_one else wit_zero),tail));;
let wit_nat bits = wit_word bits wit_null;;
let wit_encode_scope words = itlist (fun bits tail -> list_mk_comb(wit_cons,[wit_nat bits;tail]))
                                    words wit_nil;;
let wit_bindings = [wit_null;wit_zero;wit_one;wit_nil;wit_cons;wit_pred];;
let wit_close scope body =
  let app = mk_comb(mk_abs(wit_ctx,concl body),scope) in
  GENL wit_bindings (EQ_MP (SYM (BETA_CONV app)) (SPEC scope (GEN wit_ctx body)));;
let rec wit_intro i items th =
  if tl items = [] then th
  else if i = 0 then DISJ1 th (list_mk_disj (tl items))
  else DISJ2 (hd items) (wit_intro (i-1) (tl items) th);;
let wit_case wit_value (idbits,words,index) =
  let id = wit_nat idbits and values = map wit_nat words in
  let equalities = map (fun a -> mk_eq(wit_value,a)) values in
  let member = prove(list_mk_disj equalities,
                     ACCEPT_TAC (wit_intro index equalities (REFL wit_value))) in
  let accepts v = list_mk_comb(wit_pred,[wit_ctx;id;v]) in
  let premises = list_mk_conj (map accepts values) in
  let selected = el index (CONJUNCTS (ASSUME premises)) in
  let scoped = prove(mk_imp(premises,accepts wit_value),
                     ACCEPT_TAC (DISCH premises selected)) in
  CONJ member scoped;;
"""


def _list(items):
    return "[" + ";".join(items) + "]"


def _word(n):
    return _list("true" if digit == "1" else "false" for digit in format(n, "b"))


def _leaf_term(scope, cases, witness, picks):
    validate_claim(scope, cases)
    if not _nat(witness) or not cases:
        raise ValueError("a witness needs a natural candidate and a nonempty current class")
    if not isinstance(picks, list) or len(picks) != len(cases):
        raise ValueError("provide one membership step per case")
    entries = []
    for (event, options), position in zip(cases, picks):
        if not _nat(position) or position >= len(options):
            raise ValueError("membership step outside the current acceptance table")
        values = _list(_word(option) for option in options)
        entries.append(f"({_word(event)},{values},{position})")
    table = _list(entries)
    return (f"wit_close (wit_encode_scope {_list(_word(n) for n in scope)}) "
            f"(end_itlist CONJ (map (wit_case (wit_nat {_word(witness)})) {table}))")


def _run_events(body, count):
    root = Path(os.environ.get("CANDLE_ROOT", Path.home() / "dev/candle")).resolve()
    command, cwd = _backend(root)
    try:
        # A transported receipt replays several closed theorems in the same
        # kernel. Keep the single-receipt budget for each, with a graph cap.
        timeout = min(120 * count, 900)
        result = subprocess.run(command, cwd=cwd, input=prelude(root) + body, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    except (OSError, subprocess.SubprocessError) as exc:
        raise ValueError(f"Candle verifier unavailable: {exc}") from exc
    diagnostics = re.findall(r"EXCEPTION:[^\n]*|(?:Type|Parse) error[^\n]*|^#?\s*ERROR:[^\n]*",
                             result.stdout, re.I | re.M)
    if result.returncode:
        raise ValueError(f"Candle verifier exited {result.returncode}: {result.stdout[-240:]}")
    if diagnostics:
        raise ValueError(f"Candle witness proof rejected: {diagnostics[0]}")
    _, *chunks = result.stdout.split(EVENT_START)
    if len(chunks) != count:
        raise ValueError("Candle witness proof produced an unexpected number of events")
    events = []
    for chunk in chunks:
        event = event_bytes(EVENT_START + chunk)
        context_hash = hashlib.sha256(event.split(CONTEXT.encode(), 1)[1]).hexdigest()
        if context_hash != PRELUDE_CONTEXT:
            raise ValueError("Candle witness proof used an unexpected logical context")
        events.append(event)
    return events


def _run(scope, cases, witness, picks):
    term = _leaf_term(scope, cases, witness, picks)
    return _run_events(_TERMS + f"let () = Kernel.print_thm ({term});;\n", 1)[0]


def prove(scope, cases, witness):
    """Build and check a portable, data-only membership derivation at the provider."""
    validate_claim(scope, cases)
    if not _nat(witness) or not cases:
        raise ValueError("a witness needs a natural candidate and a nonempty current class")
    picks = []
    for _, options in cases:
        if witness not in options:
            raise ValueError("candidate has no membership step for a current case")
        picks.append(options.index(witness))
    event = _run(scope, cases, witness, picks)
    return {"profile": PROFILE, "picks": picks,
            "event_sha256": hashlib.sha256(event).hexdigest()}


def replay(scope, cases, witness, certificate):
    """Check the proof against the receiver's claim and return the exact kernel export."""
    if isinstance(certificate, dict) and certificate.get("profile") in ("common-transport-v1", "common-row-map-v1"):
        from .transport import replay as replay_transport
        return replay_transport({"scope": scope, "cases": cases}, witness, certificate)
    if (not isinstance(certificate, dict) or set(certificate) != {"profile", "picks", "event_sha256"}
            or certificate["profile"] != PROFILE or not isinstance(certificate["event_sha256"], str)
            or not re.fullmatch(r"[0-9a-f]{64}", certificate["event_sha256"])):
        raise ValueError("malformed Candle witness certificate")
    event = _run(scope, cases, witness, certificate["picks"])
    digest = hashlib.sha256(event).hexdigest()
    if digest != certificate["event_sha256"]:
        raise ValueError("Candle certificate names another sequent or scope")
    return event


def verify(scope, cases, witness, certificate):
    """Return the identity of the independently replayed theorem."""
    return hashlib.sha256(replay(scope, cases, witness, certificate)).hexdigest()


def main():
    parser = argparse.ArgumentParser(description="Replay a witness proof against an owner's claim")
    parser.add_argument("claim", type=Path, help="owner's JSON object containing scope and cases")
    parser.add_argument("reply", type=Path, help="provider's addressed witness reply")
    parser.add_argument("--save-event", type=Path, help="write the kernel's sequent and context")
    args = parser.parse_args()
    try:
        if args.claim.stat().st_size > 262144 or args.reply.stat().st_size > MAX_RECEIPT_BYTES:
            raise ValueError("input exceeds the finite profile size limit")
        claim = json.loads(args.claim.read_text())
        reply = json.loads(args.reply.read_text())
        event = replay(claim["scope"], claim["cases"], reply["witness"], reply["proof"])
        if args.save_event:
            args.save_event.write_bytes(event)
        print(hashlib.sha256(event).hexdigest())
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.exit(1, f"Witness replay rejected: {error}\n")


if __name__ == "__main__":
    main()
