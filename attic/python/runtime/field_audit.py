"""Replay the field turns accepted by this custodian at their recorded cuts."""
from calculus.check import check
from calculus.framed_future import certified_field
from calculus.notation import fields, nat
from . import field_forecast_donor, field_forecast_store as forecast, field_provenance, field_store
from . import growing_requests, json_words, observed_run
from .capsule_store import first_event, packed
from .language import decimal_text


def initial(store, branch, state, birth):
    """Recover the open prefix or immediate settlement at the branch's birth."""
    result = birth["result"]
    base = state["base"]
    if birth["op"] == "install-fields":
        pin = result["origin"]
        image = store.one("SELECT image FROM field_imports WHERE world=? AND root=?",
                          decimal_text(pin["world"]), decimal_text(pin["root"]))
        if (image is None or pin != state["origin"] or image["revision"] != result["revision"]
                or packed(image["base"]) != packed(base) or packed(image["schema"]) != packed(state["schema"])):
            raise ValueError("field branch has no matching import")
        field_store.validate(store, image)
        snapshot = dict(revision=image["revision"], archive=image["archive"], completed=None)
        field_store.inherit_guard(store, branch, snapshot, image, birth["registration"])
        return image["revision"], image["archive"], None, snapshot.get("forecast_guard"), image.get("forecast_receipts", [])
    if birth["op"] == "regraft-fields":
        edge = state["regraft"]
        field_store.validate(store, edge["source"])
        decision = field_provenance.admit(store, edge["source"], base, state["schema"],
                                         edge["program"], edge["cut"])
    elif birth["op"] == "start-fields":
        cut = growing_requests.current_cut(store, result["cut_version"])
        decision = field_store.judge(store, cut, [], base=base, schema=state["schema"])
    else:
        raise ValueError("unknown field branch registration")
    # Registration labels the admitted worker response with a branch operation.
    if any(packed(result.get(key)) != packed(value) for key, value in decision.items() if key != "op"):
        raise ValueError("field registration differs from its original decision")
    field_store.check_receipt(base, decision)
    completed = result if decision["status"] == "returned" else None
    snapshot = dict(revision=result["revision"], archive=decision.get("archive"), completed=completed)
    if birth["op"] == "regraft-fields":
        field_store.inherit_guard(store, branch, snapshot, state["regraft"]["source"], {})
    return snapshot["revision"], snapshot["archive"], completed, snapshot.get("forecast_guard"), []


def replay(store, branch, state, *, at_revision=None):
    start, archive, completed, guard, inherited = initial(store, branch, state, first_event(store, branch))
    pinned = archive if start == at_revision else None
    revision = start
    turns = []
    receipts = list(inherited)
    spent = None

    # Reconstruct the question from the field prefix at registration. The
    # donor's recorded offer must belong to this particular custodian and run.
    def open_guard(spec):
        snapshot = dict(archive=archive, revision=revision, completed=completed)
        forecast.inherit(store, branch, snapshot, spec)
        return snapshot.get("forecast_guard")

    runs = {entry["index"]: entry["run"] for entry in state.get("input_runs", [])}
    if len(runs) != len(state.get("input_runs", [])):
        raise ValueError("duplicate producing run for a field index")
    if any(index < 0 or index >= state["revision"] for index in runs):
        raise ValueError("producing run outside the received field prefix")
    events = store.db.execute("SELECT event FROM journal WHERE branch=? ORDER BY sequence", (branch,))
    for (payload,) in events:
        event = json_words.loads(payload)
        if event["op"] == "guard-field-forecast":
            if guard is not None or spent is not None or event["revision"] != revision:
                raise ValueError("forecast guard does not address a fresh open revision")
            guard = open_guard(forecast.portable({"forecast_guard": {"question": event["question"]}}))
            if packed(guard["question"]) != packed(event["question"]):
                raise ValueError("forecast registration names a different field checkpoint")
            continue
        if event["op"] == "chart-field-forecast":
            if guard is None or spent is not None or event["revision"] != revision:
                raise ValueError("forecast chart has no open guard at this revision")
            forecast.prepend_chart(store, guard, event["charts"], event["chart"])
            forecast.attach_origin_offer(store, dict(state, revision=revision, archive=archive), guard)
            continue
        if event["op"] == "deliver-field-forecast":
            if guard is None or forecast.effective_offer(guard) is not None or spent is not None or event["revision"] != revision:
                raise ValueError("forecast offer has no matching open guard")
            cut = growing_requests.current_cut(store, event["cut_version"])
            question = guard["question"]
            if question["world"] == store.world:
                issued = field_forecast_donor.recall(store, question["caller"], question["branch"], question["slot"])
                if packed(issued) != packed(event["reply"]):
                    raise ValueError("forecast delivery differs from this donor's recorded reply")
            delivery = field_forecast_donor.recheck(store, question, event["reply"], cut["facts"])
            if not forecast.retain_offer(delivery):
                raise ValueError("archived forecast offer was inadmissible at delivery")
            guard["reply"] = event["reply"]
            continue
        if event["op"] == "field-forecast-spent":
            record = event["record"]
            if (spent is not None or record["revision"] != revision or record["world"] != store.world
                    or decimal_text(record["branch"]) != branch
                    or packed(guard) != packed(record["guard"])):
                raise ValueError("spent forecast does not match the guard on this field")
            spent = record
            continue
        if event["op"] != "supply-field":
            continue
        if completed is not None or event["revision"] != revision:
            raise ValueError("accepted field turns do not form a contiguous open history")
        slot = store.db.execute("SELECT submission,outcome FROM field_inputs WHERE branch=? AND revision=?",
                                (branch, decimal_text(revision))).fetchone()
        if slot is None:
            raise ValueError("accepted field has no retry receipt")
        intent = json_words.loads(slot[0])
        if isinstance(intent, dict):
            source = "from_capsule" if "from_capsule" in intent else "value"
            required = [source, "filling"] if spent is not None else [source]
            path = spent["guard"].get("charts", []) if spent is not None else []
            if path:
                required.append("charts")
            fields(intent, required)
            if packed(path) != packed(intent.get("charts", [])):
                raise ValueError("field retry receipt records a different forecast chart history")
            if source == "value" and spent is None:
                raise ValueError("unguarded literal field turn has a malformed retry receipt")
        if isinstance(intent, dict) and "from_capsule" in intent:
            run = runs.get(revision)
            if run is None or (run["world"], run["branch"]) != (store.world, nat(intent["from_capsule"])):
                raise ValueError("field turn does not identify its producing run")
            value = observed_run.verify(store, run)["value"]
        else:
            value = nat(intent["value"] if isinstance(intent, dict) else intent)
            if revision in runs:
                raise ValueError("literal field turn cites a producing run")
        if value != event["value"]:
            raise ValueError("submitted field differs from the observed value")
        cut = growing_requests.current_cut(store, event["cut_version"])
        if guard is not None or spent is not None:
            if (spent is None or not isinstance(intent, dict) or packed(intent.get("filling")) != packed(spent["filling"])
                    or packed(dict(cut, world=store.world)) != packed(spent["cut"])):
                raise ValueError("guarded turn lacks its exact filling and current-cut receipt")
            forecast.audit_spent(store, spent, archive, value, state["base"])
            receipts.append(spent)
            guard = spent = None
        asked = field_store.judge(store, cut, [], archive=archive)
        if asked["status"] != "awaiting-field":
            raise ValueError("accepted field had no open question at its recorded cut")
        field_store.check_receipt(state["base"], asked)
        decision = field_store.judge(store, cut, [value], archive=archive)
        if decision["status"] not in ("awaiting-field", "returned"):
            raise ValueError("field was refused at its recorded cut")
        field_store.check_receipt(state["base"], decision)
        outcome = field_store.result(decision, cut, revision + 1)
        if packed(outcome) != packed(json_words.loads(slot[1])):
            raise ValueError("field retry receipt differs from the worker at its original cut")
        turns.append(dict(revision=revision, submission=intent, value=value,
                          cut_version=cut["version"], input_address=asked["address"],
                          address=decision["address"]))
        revision += 1
        archive = decision.get("archive")
        if revision == at_revision:
            pinned = archive
        completed = outcome if decision["status"] == "returned" else None
    count, = store.db.execute("SELECT count(*) FROM field_inputs WHERE branch=?", (branch,)).fetchone()
    if (spent is not None or packed(guard) != packed(state.get("forecast_guard"))
            or packed(receipts) != packed(state.get("forecast_receipts", []))
            or count != len(turns) or revision != state["revision"] or archive != state["archive"]
            or packed(completed) != packed(state["completed"])):
        raise ValueError("the persisted field branch differs from its replay")
    history = dict(op="field-history", inherited_revision=start, revision=revision,
                   turns=turns, completed=completed)
    return history, pinned


def audit(store, branch, state, req):
    fields(req, ["op", "branch"])
    history, _ = replay(store, branch, state)
    return history


def future(store, req):
    """Check an archived forecast or author one at an open, journaled revision."""
    cut = growing_requests.current_cut(store)
    if "archive" in req and "branch" not in req and "revision" not in req:
        fields(req, ["op", "archive"])
        outcome = check(dict(req, facts=cut["facts"]), kernel=store.kernel)
        return dict(outcome, cut_version=cut["version"])
    donor = "archive" in req
    inputs = ["archive"] if donor else ["arity", "slots", "certificate"]
    fields(req, ["op", "branch", "revision", *inputs])
    branch, revision = nat(req["branch"]), nat(req["revision"])
    pin = dict(world=store.world, branch=branch, revision=revision)
    state = store.state(decimal_text(branch))
    if state.get("kind") != "fields":
        raise ValueError("framed futures require a field branch")
    _, archive = replay(store, decimal_text(branch), state, at_revision=revision)
    if archive is None:
        raise ValueError("the branch has no open field checkpoint at that revision")
    claim = {k: req[k] for k in ["op", *inputs]}
    if not donor:
        claim["field"] = archive
    outcome = check(dict(claim, facts=cut["facts"]), kernel=store.kernel)
    if donor and outcome["status"] != "malformed":
        actual = certified_field(outcome["archive"])
        if actual != archive:
            offset = next((i for i, (a, b) in enumerate(zip(archive, actual)) if a != b),
                          min(len(archive), len(actual)))
            mismatch = dict(offset=offset, expected_length=len(archive), actual_length=len(actual),
                            expected=archive[offset] if offset < len(archive) else None,
                            actual=actual[offset] if offset < len(actual) else None)
            return dict(op=req["op"], backend=outcome["backend"], status="frame-mismatch", accepted=False,
                        archive=outcome["archive"], mismatch=mismatch, cut_version=cut["version"], pin=pin)
    return dict(outcome, cut_version=cut["version"], pin=pin)
