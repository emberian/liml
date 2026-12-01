"""Finite alternatives for funding a scoped return at a particular receiving cut.

The formula is one disjunction per active site. Old derivations are offers for
local replay; a prospective donor token requires an actual addressed proof.
"""
from calculus.notation import fields, nat
from . import scoped_ground, scoped_ground_candle, scoped_ground_origins, scoped_store
from .capsule_store import packed
from .language import decimal_text
from .vat import Refused


def describe(target, available, maps):
    rows = [{"label": label, "origins": [], "can_request": target["candidate"] in options}
            for label, options in target["claim"]["cases"]]
    offers = []
    for source in available:
        _, edges = scoped_ground_candle.projection_edges(target, [source], maps)
        labels = [row["label"] for row, edge in zip(rows, edges) if edge is not None]
        if not labels:
            continue
        key = scoped_ground_origins._receipt_id(source)
        for row, edge in zip(rows, edges):
            if edge is not None:
                row["origins"].append(key)
        offers.append({"id": key, "event": source["proof"]["event_sha256"], "ticket": source["ticket"],
                       "labels": labels})
    return {"claim": target["claim"], "offers": offers, "cases": rows}


def _clauses(menu):
    for row in menu["cases"]:
        atoms = {("origin", key) for key in row["origins"]}
        if row["can_request"]:
            atoms.add(("fresh", row["label"]))
        yield row["label"], atoms


def _atoms(menu, bank):
    fields(bank, ["origins", "fresh"])
    origins, fresh = bank["origins"], bank["fresh"]
    if (not isinstance(origins, list) or not all(isinstance(key, str) for key in origins)
            or not isinstance(fresh, list) or not all(type(label) is int and label >= 0 for label in fresh)):
        raise Refused("malformed receiving support bank")
    requested = {("origin", key) for key in origins} | {("fresh", label) for label in fresh}
    if len(requested) != len(origins) + len(fresh):
        raise Refused("duplicate evidence in the support bank")
    offered = {atom for _, clause in _clauses(menu) for atom in clause}
    if not requested <= offered:
        raise Refused("support bank mentions proof or donor case outside this cut")
    return requested


def _bank(atoms):
    return {"origins": sorted(k for tag, k in atoms if tag == "origin"),
            "fresh": sorted(k for tag, k in atoms if tag == "fresh")}


def assess(menu, bank):
    held = _atoms(menu, bank)
    remaining = [label for label, choices in _clauses(menu) if choices.isdisjoint(held)]
    return {"covered": not remaining, "remaining": remaining}


def minimal_extensions(menu, bank):
    """Lazily enumerate all inclusion-minimal additional token banks for these offers."""
    held = _atoms(menu, bank)
    clauses = [choices for _, choices in _clauses(menu) if choices.isdisjoint(held)]
    emitted = set()

    def extend(chosen):
        # A token without a private clause cannot become essential by adding tokens.
        if any(not any(row & chosen == {atom} for row in clauses) for atom in chosen):
            return
        unmet = next((row for row in clauses if row.isdisjoint(chosen)), None)
        if unmet is not None:
            for atom in sorted(unmet):
                yield from extend(chosen | {atom})
        elif chosen not in emitted:
            emitted.add(chosen)
            yield _bank(chosen)

    yield from extend(frozenset())


def selected(target, available, maps, bank):
    menu = describe(target, available, maps)
    answer = assess(menu, bank)
    if not answer["covered"]:
        raise Refused(f"support bank leaves active cases outstanding {answer['remaining']}")
    origins = {scoped_ground_origins._receipt_id(source): source for source in available}
    return [origins[key] for key in bank["origins"]]


def read_cut(store, branch, state, ticket, fact):
    """Read the addressed support relation in the caller's SQLite transaction."""
    if state.get("kind") != "scoped" or packed(scoped_store.ticket(store, branch, state)) != packed(ticket):
        raise Refused("stale or foreign support query")
    target = scoped_ground._subject(store, branch, state, fact)
    rule = scoped_ground.rule_for(state["live_policy"], fact[:2])
    available = scoped_ground_origins.eligible(store, branch, state, fact, rule["provider"])
    return describe(target, available, rule.get("row_maps")), rule


def query(store, req):
    fields(req, ["op", "branch", "ticket", "fact"], ["bank"])
    branch = decimal_text(nat(req["branch"]))
    with store.transaction(read=True):
        state = store.state(branch)
        menu, _ = read_cut(store, branch, state, req["ticket"], req["fact"])
    scoped_ground.check_return_authority(store, state, branch=branch)
    bank = req.get("bank", {"origins": [], "fresh": []})
    return {**menu, "ticket": req["ticket"], **assess(menu, bank)}


def funding_tape(menu, bank):
    """Encode rrx_packet's scalar environment and postfix source for this cut's clauses.

    Even tokens identify whole receipts by ordinal in this pinned menu. Odd
    tokens name fresh cases by label. The native program checks whether the
    supplied token rows hit every target clause.
    """
    _atoms(menu, bank)
    origins = {offer["id"]: 2 * i for i, offer in enumerate(menu["offers"])}
    tokens = [origins[k] for k in bank["origins"]] + [2 * label + 1 for label in bank["fresh"]]
    cells = [[0, 0, 0, 0, 0, 0, 0, t] for t in tokens]
    tape = []
    for case in menu["cases"]:
        choices = [origins[k] for k in case["origins"]]
        if case["can_request"]:
            choices.append(2 * case["label"] + 1)
        for choice in choices:
            # rrx_token searches the bank from its last cell to its first.
            for i in reversed(range(len(cells))):
                tape.extend((0, choice, 1, i, 7, 3, 0, 1))
            tape.extend((0, 0))
            tape.extend([4] * len(cells))
            tape.extend((0, 1))
        tape.extend((0, 0))
        tape.extend([4] * len(choices))
    tape.extend((0, 1))
    tape.extend((0, 0, 4) * len(menu["cases"]))
    return cells, tape
