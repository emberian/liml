"""Bind a donor forecast to one open field turn and admit its concrete input."""

from calculus.hole_future import _event as event_words
from calculus.notation import fields, nat, sequence
from calculus.requests import term
from . import field_forecast, field_forecast_donor as donor, field_store, growing_requests
from .capsule_store import packed
from .language import decimal_integer, decimal_text


def validate_spec(spec):
    fields(spec, ["provider", "arity", "slots", "event"], ["charts"])
    provider = fields(spec["provider"], ["world", "root"])
    nat(provider["world"])
    nat(provider["root"])
    nat(spec["arity"])
    slots = sequence(spec["slots"], "forecast slots")
    if not slots:
        raise ValueError("a field forecast requires a nonempty sequence of slots")
    for slot in slots:
        term(slot)
    event_words(spec["event"])
    field_forecast.validate_charts(spec.get("charts", []), spec["arity"])
    return spec


def _spec(question):
    return dict(provider={k: question[k] for k in ("world", "root")},
                **{k: question[k] for k in ("arity", "slots", "event")})


def portable(state):
    guard = state.get("forecast_guard")
    if guard is None:
        return None
    spec = _spec(guard["question"])
    if guard.get("charts"):
        spec["charts"] = guard["charts"]
    return spec


def question(world, branch_number, revision, archive, spec):
    return dict(caller=world, branch=branch_number, slot=revision, revision=revision,
                field=archive, **spec["provider"], **{k: spec[k] for k in ("arity", "slots", "event")})


def inherit(store, branch, state, spec):
    """Give the receiving branch its own address for the original donor experiment."""
    if spec is None:
        return
    validate_spec(spec)
    if state["completed"] is not None or not state["archive"]:
        raise ValueError("a forecast guard requires an open field revision")
    q = question(store.world, decimal_integer(branch), state["revision"], state["archive"], spec)
    state["forecast_guard"] = dict(question=q, reply=None)
    if spec.get("charts"):
        state["forecast_guard"]["charts"] = spec["charts"]


def external_arity(guard):
    charts = guard.get("charts", [])
    return charts[0]["arity"] if charts else guard["question"]["arity"]


def effective_offer(guard):
    return guard.get("carried", guard["reply"])


def attach_carried(store, guard, offer):
    """Attach the original addressed offer to a charted child on the same field."""
    if not guard.get("charts") or effective_offer(guard) is not None:
        raise ValueError("carrying a forecast requires an unfilled charted guard")
    guard["carried"] = donor.bind_carried(store, guard["question"], offer)


def attach_origin_offer(store, state, guard):
    """Recover a dormant offer only from the immutable checkpoint used at birth."""
    if not guard.get("charts") or effective_offer(guard) is not None:
        return
    origin = state.get("origin")
    if origin:
        image = store.one("SELECT image FROM field_imports WHERE world=? AND root=?",
                          decimal_text(origin["world"]), decimal_text(origin["root"]))
    else:
        image = state.get("regraft", {}).get("source")
    if not image or not image.get("forecast_offer"):
        return
    q = guard["question"]
    source = image.get("forecast_guard", {})
    spec = _spec(q)
    if (q["revision"] == image["revision"] and packed(q["field"]) == packed(image["archive"])
            and all(packed(source.get(k)) == packed(v) for k, v in spec.items())):
        attach_carried(store, guard, image["forecast_offer"])


def prepend_chart(store, guard, prior, chart):
    """Prepend a scoped coordinate map if the installed chain matches the caller's."""
    if packed(guard.get("charts", [])) != packed(sequence(prior, "previous charts")):
        raise ValueError("forecast chart history has changed")
    field_forecast.check_chart(store, chart, external_arity(guard))
    guard["charts"] = [chart, *prior]


def _chart(store, branch, state, req):
    fields(req, ["op", "branch", "revision", "charts", "chart"])
    revision = nat(req["revision"])
    prior = sequence(req["charts"], "previous charts")
    active = revision == state["revision"] and state["completed"] is None
    guard = state.get("forecast_guard") if active else None
    if not active:
        record = _consumed(store, branch, state, revision)
        guard = record["guard"] if record is not None else None
    if guard is None:
        raise ValueError("chart does not address a guarded field revision")
    requested = [req["chart"], *prior]
    current = guard.get("charts", [])
    # Once more stages have been installed, an acknowledged edit remains a suffix.
    if packed(current[-len(requested):]) == packed(requested):
        return dict(op=req["op"], status="charted", revision=revision, charts=requested, duplicate=True)
    if not active:
        raise ValueError("a spent forecast cannot acquire a new chart")
    prepend_chart(store, guard, prior, req["chart"])
    attach_origin_offer(store, state, guard)
    store.save(branch, state)
    store.event(branch, op=req["op"], revision=revision, charts=prior, chart=req["chart"])
    return dict(op=req["op"], status="charted", revision=revision, charts=requested, duplicate=False)


def _consumed(store, branch, state, revision):
    # A carry includes receipts from earlier owners. Only this local slot can be retried.
    for record in reversed(state.get("forecast_receipts", [])):
        if (record["world"], record["branch"], record["revision"]) == (
                store.world, decimal_integer(branch), revision):
            return record
    return None


def _register(store, branch, state, req):
    fields(req, ["op", "branch", "revision", "arity", "slots", "event", "provider"])
    spec = validate_spec({k: req[k] for k in ("arity", "slots", "event", "provider")})
    revision = nat(req["revision"])
    guard = state.get("forecast_guard")
    if revision != state["revision"] or state["completed"] is not None:
        spent = _consumed(store, branch, state, revision)
        if spent is None:
            raise ValueError("guard addresses a different or closed field revision")
        guard = spent["guard"]
    if guard is not None:
        if packed(_spec(guard["question"])) != packed(spec):
            raise ValueError("this field revision is bound to a different forecast")
        return dict(op=req["op"], status="guarded", question=guard["question"], duplicate=True)
    inherit(store, branch, state, spec)
    question = state["forecast_guard"]["question"]
    store.save(branch, state)
    store.event(branch, op=req["op"], revision=revision, question=question)
    return dict(op=req["op"], status="guarded", question=question, duplicate=False)


def retain_offer(verdict):
    """Well-framed immutable answers survive a change of the receiver's fact cut."""
    return verdict["status"] not in ("forecast-mismatch", "malformed")


def _deliver(store, branch, state, req):
    fields(req, ["op", "branch", "reply"])
    reply = fields(req["reply"], ["question", "archive"])
    revision = nat(reply["question"]["revision"])
    guard = state.get("forecast_guard")
    if guard is None or revision != state["revision"]:
        old = _consumed(store, branch, state, revision)
        if old is None or packed(old["guard"]["reply"]) != packed(reply):
            raise ValueError("forecast delivery does not address an outstanding field revision")
        return dict(op=req["op"], status="forecast-spent", accepted=True, duplicate=True,
                    revision=revision, cut_version=old["cut"]["version"])
    if "carried" in guard:
        raise ValueError("this charted guard already holds its original addressed offer")
    q = guard["question"]
    if q["world"] == store.world:
        original = donor.recall(store, q["caller"], q["branch"], q["slot"])
        if packed(original) != packed(reply):
            raise ValueError("forecast delivery differs from this donor's recorded reply")
    duplicate = guard["reply"] is not None
    if duplicate and packed(guard["reply"]) != packed(reply):
        raise ValueError("another proof offer occupies this forecast slot")
    cut = growing_requests.current_cut(store)
    verdict = donor.recheck(store, q, reply, cut["facts"])
    # A well-framed offer can arrive before the needed facts. Keep its bytes so
    # the receiving vat can retry offline. Each supply checks them at its own cut.
    if not duplicate and retain_offer(verdict):
        guard["reply"] = reply
        store.save(branch, state)
        store.event(branch, op=req["op"], revision=revision, reply=reply, cut_version=cut["version"])
    status = "forecast-admitted" if verdict["accepted"] else verdict["status"]
    return dict(verdict, op=req["op"], status=status, duplicate=duplicate, revision=revision,
                cut_version=cut["version"])


def handle(store, branch, state, req):
    if state.get("kind") != "fields":
        raise ValueError("a forecast guard requires a dependent field branch")
    if req["op"] == "guard-field-forecast":
        return _register(store, branch, state, req)
    if req["op"] == "chart-field-forecast":
        return _chart(store, branch, state, req)
    if req["op"] == "deliver-field-forecast":
        return _deliver(store, branch, state, req)
    fields(req, ["op", "branch"])
    if req["op"] != "field-forecast-question" or state.get("forecast_guard") is None:
        raise ValueError("no pending field forecast on this branch")
    guard = state["forecast_guard"]
    if effective_offer(guard) is not None:
        return dict(op="field-forecast-held", status="offer-held", revision=state["revision"])
    return dict(op="ask-field-forecast", question=guard["question"])


def _opening(store, base, archive, cut):
    opened = field_store.judge(store, cut, [], archive=archive)
    if opened["status"] in ("awaiting-field", "returned"):
        field_store.check_receipt(base, opened)
    if opened["status"] == "returned":
        return dict(accepted=False, status="forecast-closed", decision=opened)
    return opened


def _check_offer(store, guard, facts):
    if "carried" in guard:
        if not guard.get("charts") or guard["reply"] is not None:
            raise ValueError("a carried forecast requires one original offer and an installed chart")
        return donor.recheck_carried(store, guard["question"], guard["carried"], facts)
    return donor.recheck(store, guard["question"], guard["reply"], facts)


def before_advance(store, branch, state, req, cut, value):
    """Within the field transaction, admit the pinned proof and the proposed first slot."""
    guard = state.get("forecast_guard")
    if value is not None and packed(sequence(req.get("charts", []), "expected forecast charts")) != packed(
            guard.get("charts", []) if guard else []):
        raise ValueError("supplied field names a different forecast chart history")
    if guard is None:
        if "filling" in req:
            raise ValueError("an explicit forecast filling requires a guarded field turn")
        return None
    question = guard["question"]
    if ((question["caller"], question["branch"], question["revision"]) !=
            (store.world, decimal_integer(branch), state["revision"])
            or packed(question["field"]) != packed(state["archive"])):
        raise ValueError("forecast guard differs from its resident's current field checkpoint")
    opened = _opening(store, state["base"], question["field"], cut)
    if opened["status"] != "awaiting-field":
        verdict = opened
    elif effective_offer(guard) is None:
        if value is None:
            return dict(op="ask-field-forecast", status="awaiting-forecast", question=question,
                        revision=state["revision"], cut_version=cut["version"])
        verdict = dict(accepted=False, status="awaiting-forecast", question=question)
    else:
        verdict = _check_offer(store, guard, cut["facts"])
        if verdict["accepted"]:
            if value is None:
                return field_store.result(opened, cut, state["revision"])
            verdict = field_forecast.realize(store, state["base"], question, value,
                                             req.get("filling"), cut["facts"], charts=guard.get("charts", []))
            if verdict["accepted"]:
                # This scratch value lives only for this transaction's field turn.
                state["_forecast_realized"] = verdict
                return None
    return dict(verdict, op="fields-" + verdict["status"], revision=state["revision"],
                cut_version=cut["version"], duplicate=False)


def spent(store, branch, state, revision, req, cut, value, outcome):
    guard = state.pop("forecast_guard", None)
    if guard is None:
        return None
    realized = state.pop("_forecast_realized")
    record = dict(revision=revision, world=store.world, branch=decimal_integer(branch),
                  cut=dict(cut, world=store.world), guard=guard, value=value,
                  filling=realized["filling"], projected=realized["projected"], outcome=outcome)
    if guard.get("charts"):
        record.update(original_filling=realized["original_filling"], chart_fillings=realized["chart_fillings"])
    store.event(branch, op="field-forecast-spent", record=record)
    return record


def audit_spent(store, record, archive, value, base):
    """Replay one receipt against its predecessor, original evidence and submitted value."""
    guard = fields(record["guard"], ["question", "reply"], ["charts", "carried"])
    trace_keys = ["original_filling", "chart_fillings"] if guard.get("charts") else []
    fields(record, ["world", "branch", "revision", "cut", "guard", "value",
                    "filling", "projected", "outcome", *trace_keys])
    world, branch, revision = (nat(record[k]) for k in ("world", "branch", "revision"))
    q = guard["question"]
    cut = fields(record["cut"], ["world", "version", "facts"])
    if ((nat(cut["world"]), nat(record["value"])) != (world, nat(value)) or
            (q["caller"], q["branch"], q["revision"], q["slot"]) != (world, branch, revision, revision)
            or packed(q["field"]) != packed(archive) or len(archive) < 2 or revision != archive[1]):
        raise ValueError("spent forecast addresses a different field turn")
    nat(cut["version"])
    validate_spec(portable({"forecast_guard": guard}))
    if world == store.world:
        if packed(cut["facts"]) != packed(growing_requests.current_cut(store, cut["version"])["facts"]):
            raise ValueError("forecast cut differs from its custodian's journal")
        event = packed(dict(op="field-forecast-spent", record=record))
        if not store.db.execute("SELECT 1 FROM journal WHERE branch=? AND event=?",
                                (decimal_text(branch), event)).fetchone():
            raise ValueError("spent forecast has no matching local field turn")
    if q["world"] == store.world and "carried" not in guard:
        original = donor.recall(store, world, branch, q["slot"])
        if packed(original) != packed(guard["reply"]):
            raise ValueError("spent forecast differs from its donor's original reply")
    if _opening(store, base, archive, cut)["status"] != "awaiting-field":
        raise ValueError("spent forecast had no open checkpoint at its recorded cut")
    verdict = _check_offer(store, guard, cut["facts"])
    if not verdict["accepted"]:
        raise ValueError("spent forecast proof fails at the recorded cut")
    realization = field_forecast.realize(store, base, q, value, record["filling"], cut["facts"],
                                         charts=guard.get("charts", []))
    if not realization["accepted"] or any(packed(realization[k]) != packed(record[k])
                                           for k in ["filling", "projected", *trace_keys]):
        raise ValueError("spent forecast inputs fail to reproduce their typed preview")
    actual = field_store.judge(store, cut, [value], archive=archive)
    if actual["status"] not in ("awaiting-field", "returned"):
        raise ValueError("guarded first input fails at the recorded cut")
    field_store.check_receipt(base, actual)
    if packed(actual) != packed(record["outcome"]):
        raise ValueError("spent forecast differs from its admitted field outcome")
