"""Typed terms, request notation, and receipts shared by request and frame judgments."""
from calculus.notation import fields, nat, sequence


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


def selection(selected):
    if not isinstance(selected, dict) or set(selected) not in ({"old"}, {"fresh"}):
        raise ValueError("select requires one old or fresh case")
    side, value = next(iter(selected.items()))
    return (1 if side == "old" else 2), nat(value)


def growth_packet(doc, facts, triples):
    fields(doc, ["op", "environment", "clock", "key", "warrant", "reply", "type",
                 "old", "fresh", "donors", "seams"], ["select", "inherit", "facts", "schedule"])
    context = request_context(doc, facts, triples)
    mode, case = selection(doc["select"]) if "select" in doc else (0, 0)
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
