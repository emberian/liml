"""Source notation for editing and resuming a serialized adaptive program."""

from .methods import compile_pair
from .notation import fields, nat, sequence


def instruction_words(instruction):
    if not isinstance(instruction, dict) or len(instruction) != 1:
        raise ValueError("expected a single capsule instruction")
    op, args = next(iter(instruction.items()))
    if op == "ask":
        fields(args, ["key", "cases", "default"])
        cases = sequence(args["cases"], "reply cases")
        return [1, nat(args["key"]), nat(args["default"]), len(cases),
                *(nat(n) for pair in cases for n in sequence(pair, "reply and target", 2))]
    if op not in ("return", "write"):
        raise ValueError(f"unknown capsule instruction {op!r}")
    coefficients = ["bias", "reply", "clock"]
    fields(args, (["grant"] if op == "write" else []) + coefficients)
    head = [2, nat(args["grant"])] if op == "write" else [0]
    return [*head, *(nat(args[name]) for name in coefficients)]


def _table_words(instructions):
    return [len(instructions), *(word for ins in instructions for word in instruction_words(ins))]


def program_words(program):
    table, _, _ = compile_pair(program, program)
    return _table_words(table)


def observation_words(rows):
    observations = sequence(rows, "observations")
    words = [len(observations)]
    for row in observations:
        key, reply, step = (nat(v) for v in sequence(row, "key, reply and clock bit", 3))
        if step > 1:
            raise ValueError("clock bit must be 0 (idle) or 1 (swap)")
        words.extend((key, reply, step))
    return words


def capsule_packet(doc):
    fields(doc, ["op", "program", "budget"], ["revised", "entry", "prefix", "facts", "grants", "charts"])
    original, edited, stride = compile_pair(doc["program"], doc.get("revised", doc["program"]))
    program = _table_words(original)
    revised = program if original is edited else _table_words(edited)
    grants = [nat(g) for g in sequence(doc.get("grants", []), "grants")]
    facts = doc.get("facts", [])
    if "charts" in doc:
        from .clockview import materialize
        facts = materialize(dict(doc, revised=edited))
    return [27, nat(doc.get("entry", 0)) * stride, nat(doc["budget"]), *program, *revised,
            *observation_words(doc.get("prefix", [])), *observation_words(facts), len(grants), *grants]


_OUTCOMES = {
    0: ("denied", ("pc", "grant")),
    1: ("value", ("pc", "value")),
    3: ("edit", ("offset",)),
    4: ("stale", ("offset",)),
    5: ("parked", ("pc", "key")),
    6: ("yield", ("pc",)),
    7: ("wrote", ("pc", "grant", "value")),
}


def capsule_verdict(doc, reply):
    if reply == [2]:
        return {"status": "bad", "accepted": False}
    if not reply or reply[0] not in _OUTCOMES:
        raise RuntimeError("unknown capsule result from the worker")
    status, labels = _OUTCOMES[reply[0]]
    size_field = 1 + len(labels)
    if len(reply) <= size_field or len(reply) != size_field + 1 + 3 * reply[size_field]:
        raise RuntimeError("truncated or trailing fields in capsule result")
    prefix = [reply[i:i + 3] for i in range(size_field + 1, len(reply), 3)]
    if any(row[2] not in (0, 1) for row in prefix):
        raise RuntimeError("invalid observation clock from the worker")
    result = dict(zip(labels, reply[1:size_field]), status=status,
                  accepted=status in ("wrote", "value"), prefix=prefix)
    if "charts" in doc:
        from .clockview import raw_prefix
        result["raw_prefix"] = raw_prefix(doc, prefix)
    return result


def run_capsule(program, revised, entry, prefix, facts, grants, budget, *, kernel=None, backend="native", charts=None):
    """Recheck a prefix and drive the revised program at the supplied cut."""
    from .check import check
    doc = dict(op="resume-capsule", program=program, revised=revised, entry=entry, prefix=prefix,
               facts=facts, grants=grants, budget=budget)
    if charts is not None:
        doc["charts"] = charts
    return check(doc, kernel=kernel, backend=backend)
