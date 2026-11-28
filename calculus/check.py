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


def clock_steps(value, schedule):
    codes = {"idle": 0, "swap": 1}
    steps = sequence(value, "clock steps")
    blocks = steps if all(isinstance(step, list) for step in steps) else [steps]
    observed = []
    for block in blocks:
        if any(type(step) is not str or step not in codes for step in block):
            raise ValueError("expected a clock word of 'idle'/'swap', or a list of such words")
        word = [codes[step] for step in block]
        observed.extend(sorted(word) if schedule == "exchange" else word)
    return observed


def request_context(doc, facts, triples):
    env = [nat(v) for v in sequence(doc["environment"], "environment")]
    clock = fields(doc["clock"], ["start", "prefix", "suffix"])
    start = nat(clock["start"])
    if start > 1:
        raise ValueError("clock start must be port 0 or 1")
    schedule = doc.get("schedule", "exact")
    if schedule not in ("exact", "exchange"):
        raise ValueError("schedule must be 'exact' or 'exchange'")
    prefix = clock_steps(clock["prefix"], schedule)
    suffix = clock_steps(clock["suffix"], schedule)
    key = fields(doc["key"], ["from", "to"])
    return [len(facts), len(env), start, len(prefix), len(suffix),
            nat(doc["warrant"]), nat(doc["reply"]), *triples, *env, *prefix, *suffix,
            *term(key["from"]), *term(key["to"])]


def request_packet(doc, facts, triples):
    fields(doc, ["op", "environment", "clock", "key", "warrant", "reply", "continuation"], ["facts", "schedule"])
    body = fields(doc["continuation"], ["term", "type"])
    opcode = 22 if doc["op"] == "transport-request" else 21
    return [opcode, *request_context(doc, facts, triples), *term(body["term"]), *ty(body["type"])]


def growth_branch(row, schedule):
    fields(row, ["case", "clock", "term"])
    steps = clock_steps(row["clock"], schedule)
    body = term(row["term"])
    return [nat(row["case"]), len(steps), len(body), *steps, *body]


def case_pairs(items, label):
    return [tuple(nat(v) for v in sequence(pair, label, 2)) for pair in sequence(items, label)]


def growth_packet(doc, facts, triples):
    fields(doc, ["op", "environment", "clock", "key", "warrant", "reply", "type",
                 "old", "fresh", "donors", "seams"], ["select", "inherit", "facts", "schedule"])
    context = request_context(doc, facts, triples)
    mode, case = 0, 0
    if "select" in doc:
        selected = doc["select"]
        if not isinstance(selected, dict) or set(selected) not in ({"old"}, {"fresh"}):
            raise ValueError("select requires one old or fresh case")
        side, value = next(iter(selected.items()))
        mode, case = (1 if side == "old" else 2), nat(value)
    schedule = doc.get("schedule", "exact")
    old = [growth_branch(row, schedule) for row in sequence(doc["old"], "old")]
    fresh = [nat(value) for value in sequence(doc["fresh"], "fresh")]
    seams = case_pairs(doc["seams"], "seams")
    incidence = set(seams)
    old_by_case = {row[0]: row for row in old}
    donors = []
    for src, dst in case_pairs(doc.get("inherit", []), "inherit"):
        if (src, dst) not in incidence or src not in old_by_case:
            raise ValueError("inherit requires an old callback and its declared seam to the fresh case")
        # Only the name changes. The worker checks this row and every one of
        # its incident seams by the same judgment as an explicit donation.
        donors.append([dst, *old_by_case[src][1:]])
    donors.extend(growth_branch(row, schedule) for row in sequence(doc["donors"], "donors"))
    return [23, mode, case, len(old), len(fresh), len(donors), len(seams),
            *(word for row in old for word in row), *fresh,
            *(word for row in donors for word in row), *(v for seam in seams for v in seam),
            *context, *ty(doc["type"])]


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


def growth_verdict(reply, selected):
    if reply == [0]:
        return {"status": "refused"}
    if reply[:1] == [3] and len(reply) > 1:
        return {"status": "awaiting", "missing": reply[1:]}
    if reply[:1] == [4] and len(reply) == 3:
        return {"status": "conflict", "seam": reply[1:]}
    if selected is None and reply == [1]:
        return {"status": "ready"}
    if selected is not None and len(reply) == 10 and reply[0] == 1:
        return {"status": "returned", "select": selected}
    raise RuntimeError("unexpected growth kernel result; build the current worker")


def ticket_receipt(reply, result_type):
    _, key, src, dst, code, old_warrant, new_warrant, old_reply, new_reply, value = reply
    return dict(key=key, source_port=src, port=dst, clock_code=code,
                source_warrant=old_warrant, warrant=new_warrant,
                source_reply=old_reply, reply=new_reply, value=value, type=result_type)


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
    args = parser.parse_args()
    try:
        quotation = load(args.quote)["quote"] if args.quote is not None else None
        result = check(load(args.judgment), backend=args.backend, receipt=args.receipt, quotation=quotation)
    except (KeyError, TypeError, ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot check judgment: {exc}\n")
    print(result_json(result))
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
