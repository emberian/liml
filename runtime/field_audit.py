"""Replay the field turns accepted by this custodian at their recorded cuts."""
from calculus.check import check
from calculus.framed_future import certified_field
from calculus.notation import fields, nat
from . import field_provenance, field_store, growing_requests, json_words, observed_run
from .capsule_store import first_event, packed
from .language import decimal_text


def initial(store, state, birth):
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
        return image["revision"], image["archive"], None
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
    return result["revision"], decision.get("archive"), result if decision["status"] == "returned" else None


def replay(store, branch, state, *, at_revision=None):
    start, archive, completed = initial(store, state, first_event(store, branch))
    pinned = archive if start == at_revision else None
    revision = start
    turns = []
    runs = {entry["index"]: entry["run"] for entry in state.get("input_runs", [])}
    if len(runs) != len(state.get("input_runs", [])):
        raise ValueError("duplicate producing run for a field index")
    if any(index < 0 or index >= state["revision"] for index in runs):
        raise ValueError("producing run outside the received field prefix")
    events = store.db.execute("SELECT event FROM journal WHERE branch=? ORDER BY sequence", (branch,))
    for (payload,) in events:
        event = json_words.loads(payload)
        if event["op"] != "supply-field":
            continue
        if completed is not None or event["revision"] != revision:
            raise ValueError("accepted field turns do not form a contiguous open history")
        slot = store.db.execute("SELECT submission,outcome FROM field_inputs WHERE branch=? AND revision=?",
                                (branch, decimal_text(revision))).fetchone()
        if slot is None:
            raise ValueError("accepted field has no retry receipt")
        intent = json_words.loads(slot[0])
        if type(intent) is dict:
            fields(intent, ["from_capsule"])
            run = runs.get(revision)
            if run is None or (run["world"], run["branch"]) != (store.world, nat(intent["from_capsule"])):
                raise ValueError("field turn does not identify its producing run")
            value = observed_run.verify(store, run)["value"]
        else:
            value = nat(intent)
            if revision in runs:
                raise ValueError("literal field turn cites a producing run")
        if value != event["value"]:
            raise ValueError("submitted field differs from the observed value")
        cut = growing_requests.current_cut(store, event["cut_version"])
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
    if (count != len(turns) or revision != state["revision"] or archive != state["archive"]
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
