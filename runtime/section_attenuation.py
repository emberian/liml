"""Derive a named subscriber interface from only a held, current public section view.

The worker checks the entire finite grant rewrite and reports its parent
questions. SQLite retains the derivation at the publishing custodian. A
subscriber receives the child pin and can query its newly named interface.
"""

from calculus.notation import fields, nat, sequence
from . import section_view, section_view_native
from .vat import Refused


def program_words(rules):
    rules = sequence(rules, "section attenuation program")
    words = [len(rules)]
    for rule in rules:
        fields(rule, ["name", "from"], ["reading", "origin", "path"])
        read = rule.get("reading", False)
        if type(read) is not bool:
            raise Refused("a section reading grant must be Boolean")
        words.extend((nat(rule["name"]), nat(rule["from"]), int(read)))
        if "origin" in rule:
            origin = fields(rule["origin"], ["expect", "as"])
            words.extend((1, nat(origin["expect"]), nat(origin["as"])))
        else:
            words.extend((0, 0, 0))
        hops = sequence(rule.get("path", []), "new section path grants")
        words.append(len(hops))
        for hop in hops:
            fields(hop, ["index", "from", "expect", "as"])
            words.extend(nat(hop[key]) for key in ("index", "from", "expect", "as"))
    return words


def decode_rows(words, start=0):
    """Read one counted public table. Caller checks the trailing trace or end marker."""
    if start >= len(words):
        raise RuntimeError("missing native section row count")
    count, pos = words[start], start + 1
    rows = []
    for _ in range(count):
        if pos + 5 > len(words):
            raise RuntimeError("incomplete native section row")
        name, code, present, handle, size = words[pos:pos + 5]
        pos += 5
        end = pos + 2 * size
        if code > 4 or present not in (0, 1) or (not present and handle) or end > len(words):
            raise RuntimeError("malformed native section row")
        steps = [[words[i], words[i + 1]] for i in range(pos, end, 2)]
        rows.append([name, code, handle if present else None, steps])
        pos = end
    return rows, pos


def run(worker, parent, methods, rules):
    """Run the checked lowering of one finite stage against the parent's public table."""
    packet = [3, len(methods), *methods, *section_view_native.table(parent)[1:], *program_words(rules)]
    reply = worker.exchange(packet)
    if reply == [0]:
        raise RuntimeError("section worker rejected its attenuation packet")
    if not reply or reply[0] not in (1, 2):
        raise RuntimeError("unknown native section attenuation result")
    rows, pos = decode_rows(reply, 1) if reply[0] == 1 else (None, 1)
    if pos >= len(reply) or len(reply) - pos - 1 != 3 * reply[pos]:
        raise RuntimeError("malformed native section attenuation trace")
    trace = [reply[i:i + 3] for i in range(pos + 1, len(reply), 3)]
    return rows, trace


def derive(store, req):
    fields(req, ["op", "root", "parent", "program"], ["methods", "portable"])
    root, parent = nat(req["root"]), nat(req["parent"])
    binding = section_view._current(store, store.world, parent)
    ceiling = section_view.allowed(binding)
    methods, portable = section_view.rights(req, ceiling, binding.get("portable", False))
    from .section_attenuation_source import resolve
    rules, selection = resolve(store, binding, req["program"])
    rows, trace = run(section_view._worker(store), binding["rows"], ceiling, rules)
    if rows is None:
        raise Refused("the parent interface did not admit this attenuation")
    # The input is already a public projection. Private clock coordinates
    # and source receipt selectors are never arguments to either evaluator.
    # save rechecks the same receiving owner under its publishing transaction.
    private = {"parent": parent, "owner": binding["owner"], "program": req["program"],
               "selection": selection, "trace": trace, "methods": methods, "portable": portable}
    return section_view.save(store, root, private, rows)
