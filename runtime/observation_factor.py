"""Compare an early middle occurrence with choosing one after an end is known.

Each leg cites a scoped observation publication in an independently opened
seal. The join identifies the archived middle occurrence by its full scoped
ticket, case, Ground, reader code and ordered candidate/readout pairs.

The owner supplies three distinct Ground roots for this question. At the
pinned owner cut, a standing policy fact (root, i, k) funds i -> k in
that root's relation. A deposit for a parked family return belongs to that
invocation. The report cites the policy, publications and middle receipt.
Enactment requires its own current authority check.
"""
from calculus.notation import fields, nat
from . import json_words, observer_representatives, scoped_observation, scoped_store
from .capsule_store import digest, packed
from .language import decimal_text
from .operation_program import OperationProgram
from .scoped_family import current_grounds
from .vat import Refused

_NO_CONSUMER = object()
_INPUTS = dict.fromkeys(("candidate", "position", "reading"), "Nat")


def _leg(store, spec, verified):
    fields(spec, ("seal", "observation"), ("reverse",))
    reverse = spec.get("reverse", False)
    if type(reverse) is not bool:
        raise Refused("an observation direction must be a Boolean")
    # A reversed use of the same immutable publication on this call can
    # reuse its checked certificate.
    item = spec["observation"]
    seal = spec["seal"]
    key = packed([seal, item])
    if key not in verified:
        verified[key] = scoped_observation.verify_publication(store, {
            "op": "verify-scoped-observation", "seal": seal, "observation": item})

    def endpoint(ticket, label, reader, rows):
        return {"ticket": item[ticket], "label": item[label], "fact": item["fact"],
                "reader": item[reader], "pairs": item[rows]}

    before = endpoint("source_ticket", "source", "before", "old_pairs")
    after = endpoint("ticket", "label", "after", "new_pairs")
    citation = {"issuer": item["issuer"], "seal": seal, "publication": digest(item),
                "certificate": verified[key], "origin": item["origin"], "reverse": reverse}
    return (after, before, citation) if reverse else (before, after, citation)


def _authorized(kernel, cut, root, source, targets):
    # Use the destination ordinal as the occurrence label. The checked
    # judgment uses exactly the triple (root, source, destination).
    required, missing = current_grounds(kernel, ((k, root, source, k) for k in targets), cut)
    unpaid = set(missing)
    return [fact[2] for fact in required if fact not in unpaid]


def _readout(kernel, program, end, direct, middle):
    readings = []
    for k in direct:
        candidate, reading = end["pairs"][k]
        word = program.run(kernel, {"candidate": candidate, "position": k, "reading": reading}).value
        if not 0 <= word < 2**64:
            raise Refused("consumer reading exceeds the observation word range")
        readings.append([k, word])
    for row in middle:
        row["readout_missing"] = observer_representatives.missing(readings, row["covered"])
    return {"program": program.source()["body"], "readings": readings,
            "uniform": [row["position"] for row in middle if not row["readout_missing"]]}


def compare(store, *, first, second, owner, origin, consumer=_NO_CONSUMER):
    """Return absolute occurrence positions in each publication's table order.

    Each admitted middle lists all second-leg ends and the direct ends it
    covers or misses. A uniform middle covers every direct end by itself.
    An unliftable direct end is missed even when the middle may depend on it.
    A supplied consumer may identify several of those ends by one result.
    """
    program = None if consumer is _NO_CONSUMER else OperationProgram.compile(_INPUTS, {}, "Nat", consumer)
    first, second, owner = json_words.loads(packed([first, second, owner]))
    fields(owner, ("branch", "ticket", "roots"))
    branch = decimal_text(nat(owner["branch"]))
    roots = fields(owner["roots"], ("direct", "first", "second"))
    if len({nat(r) for r in roots.values()}) != 3:
        raise Refused("the direct and two stage relations need distinct owner roots")
    origin = nat(origin)
    verified = {}
    start, outgoing, left = _leg(store, first, verified)
    incoming, end, right = _leg(store, second, verified)
    if packed(outgoing) != packed(incoming):
        raise Refused("the observations do not share the same middle occurrence table and cut")
    # When both legs read the old side they cite the same actual saved
    # proof, even when two receipts would give identical data at this case.
    if left["reverse"] and not right["reverse"] and left["origin"] != right["origin"]:
        raise Refused("the middle occurrences cite different archived proof receipts")
    if origin >= len(start["pairs"]):
        raise Refused("the selected origin is outside the archived table")

    reading = start["pairs"][origin][1]
    middles = [j for j, (_, value) in enumerate(outgoing["pairs"]) if value == reading]
    ends = [k for k, (_, value) in enumerate(end["pairs"]) if value == reading]
    # Verification of immutable seals opens its own read transaction. The
    # three policy queries share this one mutable owner snapshot.
    with store.transaction(read=True):
        state = store.state(branch)
        if state.get("kind") != "scoped":
            raise Refused("the gate owner needs a scoped branch")
        if packed(scoped_store.ticket(store, branch, state)) != packed(owner["ticket"]):
            raise Refused("the owner cut for the observation gates is stale or foreign")
        cut = state["live_policy"].get("grounds", [])
        direct = _authorized(store.kernel, cut, roots["direct"], origin, ends)
        allowed = _authorized(store.kernel, cut, roots["first"], origin, middles)
        middle = []
        reachable = set()
        for position in allowed:
            replies = _authorized(store.kernel, cut, roots["second"], position, ends)
            admitted = set(replies)
            reachable.update(admitted)
            middle.append({"position": position, "ends": replies,
                           "covered": [k for k in direct if k in admitted],
                           "missing": [k for k in direct if k not in admitted]})
    result = {"owner": owner, "publications": [left, right], "origin": origin,
              "tables": [start, outgoing, end], "direct": direct, "middle": middle,
              "uniform": [row["position"] for row in middle if not row["missing"]],
              "unliftable": [k for k in direct if k not in reachable]}
    if program is not None:
        result["consumer"] = _readout(store.kernel, program, end, direct, middle)
    return result
