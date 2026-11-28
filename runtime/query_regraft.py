"""Bind a protected write to a live query returning (admit, payload)."""
from . import environment_store
from .capsule_store import digest, packed
from .language import decimal_text
from .vat import AvailableRead, ExpiredCut, Refused


def capture(store, branch):
    query = environment_store._state(store, decimal_text(branch))
    if query is None:
        raise Refused("a query-conditioned write requires a registered query branch")
    contract = environment_store.descriptor(store, query)
    if packed(contract["result_type"]) != packed(("Pair", "Bool", "Nat")):
        raise Refused("the write query must return a Boolean decision and a natural payload")
    environment_store.confirm_cut(store, query)
    return {"contract": contract, "captured": query["ticket"]}


def observe(store, gate):
    """Inspect the very query staged by this actor, under the regraft writer lock."""
    captured = gate["captured"]
    query = environment_store._state(store, decimal_text(captured["branch"]))
    if (captured["world"] != store.world or query is None or
            packed(environment_store.descriptor(store, query)) != packed(gate["contract"])):
        return {"op": "refused", "reason": "query-rebound"}, None
    try:
        environment_store.confirm_cut(store, query)
    except AvailableRead as ready:
        return {"op": "await-query", "ticket": query["ticket"], "pending": query["result"]["pending"],
                "refresh": ready.ticket}, None
    except ExpiredCut:
        return {"op": "refused", "reason": "query-revoked"}, None
    result = query["result"]
    if result["status"] == "pending":
        return {"op": "await-query", "ticket": query["ticket"], "pending": result["pending"]}, None
    decision, payload = result["value"]
    if not decision:
        return {"op": "refused", "reason": "query-declined", "ticket": query["ticket"],
                "statement": result["statement"], "proof": result["proof"]}, None
    root = int(digest(["guarded-query-seal/1", query["ticket"]]), 16)
    evidence = {**gate, "ticket": query["ticket"], "seal": root,
                "statement": result["statement"], "proof": result["proof"]}
    return {"value": payload, "evidence": evidence}, query
