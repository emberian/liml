"""Realize a resident's forecast inputs and preview their typed field event."""

from calculus.check import check
from calculus.notation import nat, sequence

from . import field_store


def input_filling(arity, value, filling):
    if filling is None:
        if arity == 0:
            return []
        if arity == 1:
            return [value]
        raise ValueError("this forecast needs an explicit filling for each hole")
    return [nat(x) for x in sequence(filling, "filling", arity)]


def observed_event(decision):
    address = decision["address"]
    if address == ["nat"]:
        kind = "Nat"
    elif len(address) == 3 and address[0] == "ground":
        kind = {"ground": address[1:]}
    else:
        raise ValueError("invalid address in field forecast")
    if decision["status"] == "awaiting-field":
        return {"field": kind}
    if decision["status"] == "returned":
        return {"result": {"type": kind, "value": decision["value"]}}
    raise ValueError("field forecast requires a typed worker event")


def realize(store, base, question, value, filling, facts):
    """Prove slot membership for this proposed input, then run the full preview."""
    arity = nat(question["arity"])
    value = nat(value)
    holes = input_filling(arity, value, filling)
    slots = sequence(question["slots"], "forecast slots")
    if not slots:
        raise ValueError("a field forecast requires at least one projected input")
    context = ["Nat"] * len(holes)
    arguments = [{"lit": x} for x in holes]
    projected = []
    for index, slot in enumerate(slots):
        run = check({"op": "run", "context": [], "type": "Nat", "facts": facts,
                     "quote": {"context": context, "term": slot, "type": "Nat"},
                     "arguments": arguments}, kernel=store.kernel)
        if not run["accepted"]:
            return dict(accepted=False, status="forecast-slot-refused", slot=index,
                        filling=holes, projected=projected)
        projected.append(run["value"])
    record = dict(filling=holes, projected=projected)
    if value != projected[0]:
        return dict(record, accepted=False, status="forecast-input-mismatch",
                    supplied=value, expected=projected[0])
    decision = field_store.judge(store, {"facts": facts}, projected, archive=question["field"])
    if decision["status"] not in ("awaiting-field", "returned"):
        return dict(record, accepted=False, status="forecast-preview-blocked", decision=decision)
    field_store.check_receipt(base, decision)
    actual = observed_event(decision)
    if actual != question["event"]:
        return dict(record, accepted=False, status="forecast-event-mismatch",
                    expected=question["event"], actual=actual)
    return dict(record, accepted=True, status="forecast-realized", event=actual)
