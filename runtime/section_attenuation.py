"""Derive a named subscriber interface from only a held, current public section view.

The worker checks the entire finite grant rewrite and reports its parent
questions. SQLite retains the derivation at the publishing custodian. A
subscriber receives the child pin and can query its newly named interface.
"""

from calculus.notation import fields, nat, sequence
from . import section_view, section_view_native
from .capsule_store import packed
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


def _answered(worker, parent, trace):
    """Record exactly the published parent calls from the checked acquisition."""
    names = {code: name for name, code in section_view_native.METHOD_CODES.items()}
    table = section_view_native.table(parent)
    cache = {}
    result = []
    for code, a, b in trace:
        key = code, a, b
        if key not in cache:
            method = names[code]
            arg = [a, b] if method == "step" else a
            value = section_view_native.read(worker, table, method, arg)
            cache[key] = {"method": method, "argument": arg,
                          "answer": list(value) if isinstance(value, tuple) else value}
        result.append(cache[key])
    return result


def _unchanged(worker, binding, ceiling, prior):
    # Roster lookup itself depends on the available methods. For example,
    # installing membership can replace an earlier ordered slot scan.
    if prior["source_methods"] != list(ceiling):
        return False
    words = section_view_native.table(binding["rows"])
    cache = {}
    for row in prior["selection"] + prior["acquired"]:
        method, arg = row["method"], row["argument"]
        address = packed([method, arg])
        if address not in cache:
            answer = section_view_native.read(worker, words, method, arg)
            cache[address] = packed(answer)
        if cache[address] != packed(row["answer"]):
            # An abandoned continuation may consult different parent names.
            # Leave its remaining reads untouched and run the source anew.
            return False
    return True


def _changed_queries(first, second):
    known = set()
    for row in first:
        known.add(packed([row["method"], row["argument"]]))
    added = []
    for row in second:
        address = packed([row["method"], row["argument"]])
        if address not in known:
            known.add(address)
            added.append({"method": row["method"], "argument": row["argument"]})
    return added


def _compare(root, prior, selected, rows, selection, acquired):
    before = prior["selection"] + prior["acquired"]
    after = selection + acquired
    prefix = 0
    for a, b in zip(before, after):
        if packed(a) != packed(b):
            break
        prefix += 1
    first = None
    if prefix != len(before) or prefix != len(after):
        first = {"before": before[prefix] if prefix < len(before) else None,
                 "after": after[prefix] if prefix < len(after) else None}
    return {"previous": root, "same_selection": packed(prior["selected"]) == packed(selected),
            "previous_ordinal": prior["selected"], "ordinal": selected,
            "same_rows": packed(prior["rows"]) == packed(rows), "prefix": prefix, "first_change": first,
            "new_reads": _changed_queries(before, after), "dropped_reads": _changed_queries(after, before)}


def derive(store, req):
    fields(req, ["op", "root", "parent"], ["program", "previous", "methods", "portable", "reissuable"])
    if ("program" in req) == ("previous" in req):
        raise Refused("supply one authored program or a previously reissuable local view")
    reissuable = req.get("reissuable", False)
    if type(reissuable) is not bool:
        raise Refused("expected a Boolean source reissue grant")
    root, parent = nat(req["root"]), nat(req["parent"])
    binding = section_view._current(store, store.world, parent)
    ceiling = section_view.allowed(binding)
    can_export = binding.get("portable", False)
    available = ceiling
    prior = None
    if "previous" in req:
        previous = nat(req["previous"])
        prior = section_view._current(store, store.world, previous)
        if prior.get("reissuable") is not True:
            raise Refused("the previous interface did not grant access to reissue its source")
        program = prior["program"]
        available = tuple(c for c in ceiling if c in section_view.allowed(prior))
        can_export = can_export and prior.get("portable", False)
    else:
        program = req["program"]
    methods, portable = section_view.rights(req, available, can_export)
    worker = section_view._worker(store)
    reused = prior is not None and _unchanged(worker, binding, ceiling, prior)
    if reused:
        rows, trace, acquired = prior["rows"], prior["trace"], prior["acquired"]
        selection, ordinal = prior["selection"], prior["selected"]
    else:
        from .section_attenuation_source import select
        rules, selection, ordinal = select(store, binding, program)
        rows, trace = run(worker, binding["rows"], ceiling, rules)
        if rows is None:
            raise Refused("the parent interface did not admit this attenuation")
        if reissuable or prior is not None:
            acquired = _answered(worker, binding["rows"], trace)
    # The input is already a public projection. Private clock coordinates
    # and source receipt selectors are never arguments to either evaluator.
    # save rechecks the same receiving owner under its publishing transaction.
    private = {"parent": parent, "owner": binding["owner"], "program": program,
               "selection": selection, "trace": trace, "methods": methods, "portable": portable}
    if reissuable or prior is not None:
        private.update(reissuable=reissuable, acquired=acquired, selected=ordinal,
                       source_methods=list(ceiling))
    if prior is not None:
        private["regraft"] = _compare(previous, prior, ordinal, rows, selection, acquired)
        private["regraft"]["transport"] = "reused" if reused else "recomputed"
    owners = (prior["owner"],) if prior is not None else ()
    return section_view.save(store, root, private, rows, issuing_owners=owners)
