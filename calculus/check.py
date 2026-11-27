"""Check a resident-calculus judgment with the translated kernel or HOL4 EVAL."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from runtime.language import NativeKernel


def load(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key {key!r}")
            result[key] = value
        return result

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def fields(value, required, optional=()):
    if not isinstance(value, dict) or not set(required) <= value.keys() <= set(required) | set(optional):
        raise ValueError(f"expected fields {', '.join(required)} with optional fields {', '.join(optional) or 'none'}")
    return value


def sequence(value, label, length=None):
    if not isinstance(value, list) or length is not None and len(value) != length:
        size = "" if length is None else f" of length {length}"
        raise ValueError(f"{label} requires a list{size}")
    return value


def nat(value):
    if type(value) is not int or value < 0:
        raise ValueError(f"expected a natural number, got {value!r}")
    return value


def term(node):
    if not isinstance(node, dict) or len(node) != 1:
        raise ValueError("expected one term constructor")
    op, args = next(iter(node.items()))
    if op in ("var", "lit"):
        return [0 if op == "var" else 1, nat(args)]
    if op == "known":
        return [4, *(nat(n) for n in sequence(args, op, 3))]
    constructors = {"add": (2, 2), "let": (3, 2), "seal": (5, 3)}
    if op not in constructors:
        raise ValueError(f"unknown term constructor {op!r}")
    opcode, arity = constructors[op]
    words = [w for child in sequence(args, op, arity) for w in term(child)]
    return [*words, opcode]


def ty(node):
    if node == "Nat":
        return [6]
    fields(node, ["ground"])
    r, q = sequence(node["ground"], "ground", 2)
    return [*term(r), *term(q), 7]


def telescope(types):
    return [w for node in reversed(sequence(types, "context")) for w in ty(node)]


def profile(facts):
    return [nat(n) for row in sequence(facts, "facts") for n in sequence(row, "fact", 3)]


def packet(doc):
    """Compile just the notation. The wire worker performs substitution and all checks."""
    if not isinstance(doc, dict):
        raise ValueError("expected a judgment")
    op = doc.get("op")
    facts = doc.get("facts", [])
    triples = profile(facts)
    if op in ("check", "quote", "check-convert"):
        fields(doc, ["op", "context", "term", "type"], ["facts"])
        return [19 if op == "check-convert" else 17, len(facts), *triples, *telescope(doc["context"]), *term(doc["term"]), *ty(doc["type"])]
    if op not in ("instantiate", "run"):
        raise ValueError("expected op check, check-convert, quote, instantiate, or run")
    fields(doc, ["op", "context", "quote", "arguments", "type"], ["facts"])
    q = fields(doc["quote"], ["context", "term", "type"])
    args = sequence(doc["arguments"], "arguments")
    src = telescope(q["context"])
    return [20 if op == "run" else 18, len(facts), len(args), len(q["context"]), *triples, *telescope(doc["context"]),
            *(w for x in reversed(args) for w in term(x)), *src, *term(q["term"]), *ty(q["type"]), *ty(doc["type"])]


def receipt_premise(directory):
    """Import a historical finite membership statement by independently replaying its proof."""
    from candle.common import MAX_RECEIPT_BYTES, verify
    claim_path, proof_path = directory / "claim.json", directory / "certificate.json"
    if claim_path.stat().st_size > 262144 or proof_path.stat().st_size > MAX_RECEIPT_BYTES:
        raise ValueError("receipt exceeds Candle's finite profile")
    claim = fields(load(claim_path), ["scope", "cases"])
    receipt = fields(load(proof_path), ["witness", "proof"])
    witness = nat(receipt["witness"])
    scope = sequence(claim["scope"], "scope")
    if len(scope) < 10 or scope[0] != 1:
        raise ValueError("expected a version-1 resident observation scope")
    digest = verify(scope, claim["cases"], witness, receipt["proof"])
    # The middle index names acceptance of this particular witness in the
    # full claim. It changes under a clock change even at the same history root.
    statement = json.dumps(["common-witness-v1", scope, claim["cases"], witness], separators=(",", ":"))
    return {"$root": nat(scope[4]), "$statement": int.from_bytes(hashlib.sha256(statement.encode()).digest(), "big"),
            "$proof": int(digest, 16)}


def resolve_slots(value, slots):
    if isinstance(value, list):
        return [resolve_slots(child, slots) for child in value]
    if isinstance(value, dict):
        return {key: resolve_slots(child, slots) for key, child in value.items()}
    if isinstance(value, str) and value.startswith("$"):
        if value not in slots:
            raise ValueError(f"unbound receipt slot {value!r}")
        return slots[value]
    return value


def hol_reply(words):
    default = str(Path(os.environ["HOLDIR"]) / "bin/hol") if "HOLDIR" in os.environ else "hol"
    if "CAKEMLDIR" not in os.environ:
        raise RuntimeError("set CAKEMLDIR to the built CakeML tree to evaluate this judgment in HOL4")
    heap = Path(os.environ["CAKEMLDIR"]) / "misc/cakeml-heap"
    proc = subprocess.run([os.environ.get("HOL", default), "run", "-q", "-b", str(heap), "calculus/eval.sml"], cwd=ROOT,
                          input=" ".join(map(str, words)) + "\n", text=True, capture_output=True)
    verdicts = [line.removeprefix("CALCULUS_RESULT ") for line in proc.stdout.splitlines()
                if line.startswith("CALCULUS_RESULT ")]
    if proc.returncode or len(verdicts) != 1:
        raise RuntimeError(f"HOL evaluation failed: {(proc.stderr or proc.stdout)[-500:]}")
    return [int(n) for n in verdicts[0].split()]


def check(doc, *, backend="native", receipt=None, quotation=None):
    if not isinstance(doc, dict):
        raise ValueError("expected a judgment")
    doc = dict(doc)
    if quotation is not None:
        if doc.get("op") not in ("instantiate", "run") or "quote" in doc:
            raise ValueError("use --quote with an instantiation or run that omits the inline quote")
        doc["quote"] = quotation
    slots = {}
    if receipt is not None:
        if "facts" in doc:
            raise ValueError("a receipt-backed judgment supplies its own evidence profile")
        slots = receipt_premise(receipt)
        doc["facts"] = [[slots[k] for k in ("$root", "$statement", "$proof")]]
    doc = resolve_slots(doc, slots)
    words = packet(doc)
    running = doc["op"] == "run"
    if backend == "native":
        reply = NativeKernel().packet(words)
    elif backend == "hol":
        reply = hol_reply(words)
    else:
        raise ValueError("unknown backend")
    accepted = len(reply) == (2 if running else 1) and reply[0] == 1
    if not accepted and reply != [0]:
        raise RuntimeError(f"unexpected calculus kernel result {reply}; build the current worker")
    result = {"accepted": accepted, "op": doc["op"], "backend": backend}
    if receipt is not None:
        result["event_sha256"] = f"{slots['$proof']:064x}"
    if accepted:
        result["type"] = doc["type"]
        if running:
            result["value"] = reply[1]
        if doc["op"] == "quote":
            result["quote"] = {k: doc[k] for k in ("context", "term", "type")}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("judgment", type=Path)
    parser.add_argument("--backend", choices=("native", "hol"), default="native")
    parser.add_argument("--receipt", type=Path, help="directory containing claim.json and certificate.json")
    parser.add_argument("--quote", type=Path, help="previous quote output to instantiate under today's evidence profile")
    args = parser.parse_args()
    try:
        quotation = load(args.quote)["quote"] if args.quote is not None else None
        result = check(load(args.judgment), backend=args.backend, receipt=args.receipt, quotation=quotation)
    except (KeyError, TypeError, ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot check judgment: {exc}\n")
    print(json.dumps(result, indent=2))
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
