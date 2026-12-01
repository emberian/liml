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

from runtime.language import NativeKernel, decimal_integer, decimal_text
from runtime import json_words
from calculus.capsule import capsule_packet, capsule_verdict
from calculus.coordinates import COORDINATE_OPS, coordinate_packet, coordinate_verdict
from calculus.conversion import FRAME_OPS, conversion_packet, conversion_verdict
from calculus.requests import (case_pairs, growth_branch, growth_packet, growth_verdict,
                               profile, request_packet, term, ticket_receipt, ty)
from calculus.notation import fields, nat, sequence
from calculus.framed_future import framed_future_packet, framed_future_verdict
from calculus.hole_future import future_packet, future_verdict
from calculus.regraft import regraft_packet, regraft_verdict
from calculus.reply import field_packet, field_verdict


def load(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key {key!r}")
            result[key] = value
        return result

    return json_words.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def result_json(value):
    """Render a judgment as JSON, preserving unbounded naturals as number tokens."""
    return json_words.dumps(value, indent=2)


def telescope(types):
    return [w for node in reversed(sequence(types, "context")) for w in ty(node)]


def policy_packet(doc):
    admit = doc["op"] == "admit-policy"
    if admit:
        fields(doc, ["op", "scenario", "commitments"])
    else:
        fields(doc, ["op", "scenario"], ["commitments"])
    words = [24]
    if "commitments" in doc:
        fixed = case_pairs(doc["commitments"], "commitments")
        if len({observation for observation, _ in fixed}) != len(fixed):
            raise ValueError("commitments must have distinct observations")
        words = [26 if admit else 25, len(fixed), *(n for pair in fixed for n in pair)]

    def emit(node):
        if type(node) is bool:
            words.append(int(node))
            return
        if not isinstance(node, dict) or len(node) != 1:
            raise ValueError("expected a Boolean or one policy scenario constructor")
        name, args = next(iter(node.items()))
        if name == "guard":
            observation, action, tail = sequence(args, name, 3)
            emit(tail)
            words.extend([2, nat(observation), nat(action)])
        elif name in ("any", "all"):
            left, right = sequence(args, name, 2)
            emit(left)
            emit(right)
            words.append(3 if name == "any" else 4)
        elif name == "choose":
            fields(args, ["at", "options"])
            observation = nat(args["at"])
            seen = set()
            for item in sequence(args["options"], "options"):
                action, tail = sequence(item, "option", 2)
                action = nat(action)
                if action in seen:
                    raise ValueError("a menu must have distinct actions")
                emit(tail)
                words.extend([2, observation, action])
                if seen:
                    words.append(3)
                seen.add(action)
            if not seen:
                words.append(0)
        else:
            raise ValueError(f"unknown policy scenario constructor {name!r}")

    emit(doc["scenario"])
    return words


def packet(doc):
    """Compile just the notation. The wire worker performs substitution and all checks."""
    if not isinstance(doc, dict):
        raise ValueError("expected a judgment")
    op = doc.get("op")
    if op == "verify-framed-future":
        return framed_future_packet(doc)
    if op == "verify-hole-future":
        return future_packet(doc)
    if op == "regraft-fields":
        return regraft_packet(doc)
    if op == "receive-fields":
        return field_packet(doc)
    if op in COORDINATE_OPS:
        return coordinate_packet(doc)
    if op in FRAME_OPS:
        return conversion_packet(doc)
    if op == "resume-capsule":
        return capsule_packet(doc)
    if op in ("solve-policy", "admit-policy"):
        return policy_packet(doc)
    facts = doc.get("facts", [])
    triples = profile(facts)
    if op in ("convert-request", "transport-request"):
        return request_packet(doc, facts, triples)
    if op == "grow-request":
        return growth_packet(doc, facts, triples)
    if op in ("check", "quote", "check-convert"):
        fields(doc, ["op", "context", "term", "type"], ["facts"])
        return [19 if op == "check-convert" else 17, len(facts), *triples, *telescope(doc["context"]), *term(doc["term"]), *ty(doc["type"])]
    if op not in ("instantiate", "run"):
        raise ValueError("unknown calculus operation")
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
                          input=" ".join(map(decimal_text, words)) + "\n", text=True, capture_output=True)
    verdicts = [line.removeprefix("CALCULUS_RESULT ") for line in proc.stdout.splitlines()
                if line.startswith("CALCULUS_RESULT ")]
    if proc.returncode or len(verdicts) != 1:
        raise RuntimeError(f"HOL evaluation failed: {(proc.stderr or proc.stdout)[-500:]}")
    return [decimal_integer(n) for n in verdicts[0].split()]


def check(doc, *, backend="native", receipt=None, quotation=None, kernel=None):
    if not isinstance(doc, dict):
        raise ValueError("expected a judgment")
    doc = dict(doc)
    if quotation is not None:
        if doc.get("op") not in ("instantiate", "run") or "quote" in doc:
            raise ValueError("use --quote with an instantiation or run that omits the inline quote")
        doc["quote"] = quotation
    slots = {}
    if receipt is not None:
        if doc.get("op") == "resume-capsule":
            raise ValueError("a capsule uses observation triples from its receiving cut")
        if doc.get("op") in ("solve-policy", "admit-policy"):
            raise ValueError("policy judgments take a finite scenario without a receipt")
        if "facts" in doc:
            raise ValueError("a receipt-backed judgment supplies its own evidence profile")
        slots = receipt_premise(receipt)
        doc["facts"] = [[slots[k] for k in ("$root", "$statement", "$proof")]]
    doc = resolve_slots(doc, slots)
    words = packet(doc)
    op = doc["op"]
    if backend == "native":
        reply = (kernel if kernel is not None else NativeKernel()).packet(words)
    elif backend == "hol":
        reply = hol_reply(words)
    else:
        raise ValueError("unknown backend")
    result = {"op": op, "backend": backend}
    if op == "verify-framed-future":
        return dict(result, **framed_future_verdict(words, reply))
    if op == "verify-hole-future":
        return dict(result, **future_verdict(words, reply))
    if op == "regraft-fields":
        return dict(result, **regraft_verdict(doc, reply))
    if op == "receive-fields":
        return dict(result, **field_verdict(doc, reply))
    if op in COORDINATE_OPS:
        return dict(result, **coordinate_verdict(doc, reply))
    if op in FRAME_OPS:
        return dict(result, **conversion_verdict(doc, reply))
    if op == "resume-capsule":
        return dict(result, **capsule_verdict(doc, reply))
    if op in ("convert-request", "transport-request", "grow-request"):
        result["schedule"] = doc.get("schedule", "exact")
    if receipt is not None:
        result["event_sha256"] = f"{slots['$proof']:064x}"
    if op == "admit-policy":
        if reply == [1]:
            return dict(result, accepted=True, status="certified")
        if len(reply) == 2 and reply[0] == 0:
            return dict(result, accepted=False, status="counterexample", default_action=reply[1])
        raise RuntimeError("unexpected policy admission result from the worker")
    if op == "solve-policy":
        if reply == [0]:
            return dict(result, accepted=False, status="impossible")
        if reply == [2]:
            raise RuntimeError("kernel rejected the compiled policy scenario")
        if reply[:1] != [1] or len(reply) % 2 != 1:
            raise RuntimeError("unexpected policy synthesis result from the worker")
        policy = [reply[i:i + 2] for i in range(1, len(reply), 2)]
        return dict(result, accepted=True, status="winning", policy=policy)
    if op == "grow-request":
        result.update(growth_verdict(reply, doc.get("select")))
        result["accepted"] = result["status"] in ("ready", "returned")
        if result["status"] == "returned":
            result.update(ticket_receipt(reply, doc["type"]))
        return result
    reply_size = {"run": 2, "convert-request": 5, "transport-request": 10}.get(op, 1)
    accepted = len(reply) == reply_size and reply[0] == 1
    if not accepted and reply != [0]:
        raise RuntimeError(f"unexpected calculus kernel result {reply}; build the current worker")
    result["accepted"] = accepted
    if accepted and op == "convert-request":
        _, key, port, clock_code, value = reply
        result.update(key=key, port=port, clock_code=clock_code, value=value, type=doc["continuation"]["type"])
    elif accepted and op == "transport-request":
        result.update(ticket_receipt(reply, doc["continuation"]["type"]))
    elif accepted:
        result["type"] = doc["type"]
        if op == "run":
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
    parser.add_argument("--frame", type=Path, help="read a conversion or coordinate frame, issued request, or field archive from a previous checker result")
    args = parser.parse_args()
    try:
        quotation = load(args.quote)["quote"] if args.quote is not None else None
        judgment = load(args.judgment)
        if args.frame is not None:
            key = {"resume-conversion": "frame", "issue-conversion": "frame",
                   "return-conversion": "issued", "seal-coordinate": "issued",
                   "return-coordinate": "frame", "observe-coordinate": "frame",
                   "regraft-fields": "archive", "verify-hole-future": "archive"}.get(judgment.get("op"))
            if judgment.get("op") == "receive-fields":
                key = "issued" if "schema" in judgment else "archive"
            if judgment.get("op") == "verify-framed-future":
                key = "field" if "certificate" in judgment else "archive"
            if key is None or key in judgment:
                raise ValueError("--frame requires an opening or return judgment without an inline frame")
            judgment[key] = load(args.frame)["archive" if key == "field" else key]
        result = check(judgment, backend=args.backend, receipt=args.receipt, quotation=quotation)
    except (KeyError, TypeError, ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot check judgment: {exc}\n")
    print(result_json(result))
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
