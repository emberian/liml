"""Realize a resident's forecast inputs and preview their typed field event."""

from calculus.check import check
from calculus.notation import fields, nat, sequence
from calculus.requests import term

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


def _requirements(node, depth):
    """Collect the declared evidence hypotheses under the chart's lexical binders."""
    tag, args = next(iter(node.items()))
    if tag == "var" and args >= depth:
        raise ValueError("chart term uses a variable outside its input context")
    if tag == "known":
        yield args
    elif tag == "let":
        yield from _requirements(args[0], depth)
        yield from _requirements(args[1], depth + 1)
    elif tag in ("add", "seal"):
        for child in args:
            yield from _requirements(child, depth)


def validate_chart(chart, target_arity, *, kernel=None):
    """A k-input chart supplies precisely one term per requested coordinate."""
    fields(chart, ["arity", "terms"])
    arity = nat(chart["arity"])
    for index, component in enumerate(sequence(chart["terms"], "chart terms", target_arity)):
        term(component)
        assumptions = list(_requirements(component, arity))
        if kernel is not None:
            formation = check({"op": "check", "context": ["Nat"] * arity, "term": component,
                               "type": "Nat", "facts": assumptions}, kernel=kernel)
            if not formation["accepted"]:
                raise ValueError(f"chart component {index} does not have type Nat in its input context")
    return arity


def check_chart(store, chart, target_arity):
    """Check formation before a durable edit. The spend checks the actual fact cut."""
    return validate_chart(chart, target_arity, kernel=store.kernel)


def validate_charts(charts, original_arity):
    """Charts run from the caller's coordinates to the donor's coordinates."""
    arity = nat(original_arity)
    for chart in reversed(sequence(charts, "forecast charts")):
        arity = validate_chart(chart, arity)
    return arity


def _missing_chart_facts(charts, facts):
    funded = {tuple(row) for row in facts}
    missing = {}
    for chart in charts:
        for component in chart["terms"]:
            for row in _requirements(component, chart["arity"]):
                fact = tuple(row)
                if fact not in funded:
                    # HOL4's df_missing retains the last occurrence of each fact.
                    missing.pop(fact, None)
                    missing[fact] = row
    return list(missing.values())


def _project(store, terms, filling, facts):
    """Evaluate in order, returning the admitted prefix up to the first refusal."""
    context = ["Nat"] * len(filling)
    arguments = [{"lit": x} for x in filling]
    values = []
    for t in terms:
        run = check({"op": "run", "context": [], "type": "Nat", "facts": facts,
                     "quote": {"context": context, "term": t, "type": "Nat"},
                     "arguments": arguments}, kernel=store.kernel)
        if not run["accepted"]:
            break
        values.append(run["value"])
    return values


def realize(store, base, question, value, filling, facts, charts=None):
    """Check each change of coordinates, then run the pinned experiment and preview."""
    if charts is None:
        charts = []
    external_arity = validate_charts(charts, question["arity"])
    value = nat(value)
    holes = input_filling(external_arity, value, filling)
    slots = sequence(question["slots"], "forecast slots")
    if not slots:
        raise ValueError("a field forecast requires at least one projected input")

    record = dict(filling=holes)
    current = holes
    if charts:
        trace = [holes]
        for stage, chart in enumerate(charts):
            coords = _project(store, chart["terms"], current, facts)
            if len(coords) != len(chart["terms"]):
                return dict(record, accepted=False, status="forecast-chart-refused",
                            stage=stage, component=len(coords),
                            chart_fillings=trace, coordinate_prefix=coords,
                            missing_chart_facts=_missing_chart_facts(charts, facts))
            current = coords
            trace.append(current)
        record.update(original_filling=current, chart_fillings=trace)
    projected = _project(store, slots, current, facts)
    record["projected"] = projected
    if len(projected) != len(slots):
        return dict(record, accepted=False, status="forecast-slot-refused", slot=len(projected))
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
