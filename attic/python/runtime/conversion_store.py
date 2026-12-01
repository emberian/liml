"""Durable capture, issue and return of a partially compared dependent request."""
from calculus.check import check
from calculus.conversion import conversion_packet
from calculus.notation import fields, nat, sequence
from calculus.requests import growth_branch
from . import conversion_evidence, conversion_replies, growing_requests as growth, json_words
from .capsule_store import digest, first_event, packed
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS conversion_archives (
  world TEXT NOT NULL, root TEXT NOT NULL, archive TEXT NOT NULL, PRIMARY KEY(world,root)
);
CREATE TABLE IF NOT EXISTS conversion_deliveries (
  branch TEXT NOT NULL, slot TEXT NOT NULL, reply TEXT NOT NULL, outcome TEXT NOT NULL,
  PRIMARY KEY(branch,slot)
);
"""


def previous(store, branch, registration):
    event = first_event(store, branch)
    if event is None:
        return None
    if event.get("registration") != registration:
        raise ValueError("branch id already has a different registration")
    return dict(event["result"], duplicate=True)


def capture(store, branch, req):
    fields(req, ["op", "branch", "request", "count"])
    source = req["request"]
    if not isinstance(source, dict) or "facts" in source:
        raise ValueError("the source custodian supplies the conversion fact cut")
    count = nat(req["count"])
    registration = {"op": req["op"], "count": count, "request": digest(source)}
    old = previous(store, branch, registration)
    if old is not None:
        return old
    cut = growth.current_cut(store)
    receipt = check({"op": "capture-conversion", "count": count, "request": source, "facts": cut["facts"]},
                    kernel=store.kernel)
    result = dict(receipt, op="conversion-capture", cut_version=cut["version"], duplicate=False)
    if receipt["status"] == "captured":
        store.new_branch(branch, {"kind": "conversion-source", "request": source, "count": count,
                                  "frame": receipt["frame"], "checked": receipt["checked"],
                                  "source_cut": cut, "completed": result})
        store.event(branch, op="start-conversion", registration=registration, result=result)
    return result


def seal(store, branch, state, root):
    rid = decimal_text(nat(root))
    known = store.one("SELECT content FROM roots WHERE id=?", rid)
    if known is not None:
        if known["kind"] == "conversion" and known["archive"]["branch"] == decimal_integer(branch):
            return known["archive"]
        raise ValueError("immutable root already has different contents")
    archive = {k: state[k] for k in ("request", "count", "frame", "checked", "source_cut")}
    archive.update(world=store.world, branch=decimal_integer(branch), root=root)
    store.db.execute("INSERT INTO roots VALUES (?,?)", (rid, packed({"kind": "conversion", "archive": archive})))
    store.event(branch, op="seal-conversion", root=root)
    return archive


def receive_archive(store, archive):
    fields(archive, ["world", "branch", "root", "count", "frame", "request", "checked", "source_cut"])
    origin = {k: nat(archive[k]) for k in ("world", "branch", "root")}
    if origin["world"] == store.world:
        raise ValueError("use another custodian for conversion transport")
    address = decimal_text(origin["world"]), decimal_text(origin["root"])
    known = store.one("SELECT archive FROM conversion_archives WHERE world=? AND root=?", *address)
    if known is not None:
        if known != archive:
            raise ValueError("a different conversion image occupies the source pin")
        return origin
    cut = fields(archive["source_cut"], ["version", "facts"])
    nat(cut["version"])
    # This receipt authenticates the published capture against its historical
    # facts. The receiving cut supplies every subsequent issue and return.
    receipt = check({"op": "capture-conversion", "request": archive["request"], "count": nat(archive["count"]),
                     "facts": cut["facts"]}, kernel=store.kernel)
    if (receipt["status"] != "captured" or packed(receipt["frame"]) != packed(archive["frame"])
            or packed(receipt["checked"]) != packed(archive["checked"])):
        raise ValueError("archive does not reproduce its native capture receipt")
    store.db.execute("INSERT INTO conversion_archives VALUES (?,?,?)", (*address, packed(archive)))
    return origin


def reply_pin(value):
    fields(value, ["world", "root"])
    return {k: nat(value[k]) for k in ("world", "root")}


def provider_list(allowed, providers):
    routes = {}
    for pin in sequence(providers, "callback providers"):
        fields(pin, ["case", "world", "root"])
        case, world, root = (nat(pin[k]) for k in ("case", "world", "root"))
        if case not in allowed or case in routes:
            raise ValueError("expected one provider per routed fresh case")
        routes[case] = {"case": case, "world": world, "root": root}
    return [routes[case] for case in sorted(routes)]


def judgment(state, facts):
    if state["answer"] is not None:
        return {"op": "return-conversion", "issued": state["issued"], "reply": state["answer"]["reply"],
                "facts": facts}
    delta = dict(state["extension"], donors=state["callbacks"], schedule=state["schedule"])
    op = "resume-conversion" if state["select"] is None else "issue-conversion"
    return {"op": op, "frame": state["frame"], "select": state["select"], "extension": delta, "facts": facts}


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"], ["select", "extension", "providers", "reply_provider"])
    a = req["archive"]
    origin = receive_archive(store, a)
    delta = fields(req.get("extension", {}), [], ["fresh", "seams", "donors", "schedule"])
    schedule = a["request"].get("schedule", "exact")
    if delta.get("donors", []) != [] or delta.get("schedule", schedule) != schedule:
        raise ValueError("conversion growth uses pinned donors and the archived schedule")
    delta = {"fresh": delta.get("fresh", []), "seams": delta.get("seams", [])}
    allowed = a["request"]["fresh"] + [nat(k) for k in sequence(delta["fresh"], "fresh")]
    routes = provider_list(allowed, req.get("providers", []))
    destination = reply_pin(req["reply_provider"]) if "reply_provider" in req else None
    select = req.get("select", a["request"].get("select"))
    registration = dict(op="install-conversion", origin=origin, select=select, extension=delta,
                        providers=routes, reply_provider=destination)
    old = previous(store, branch, registration)
    if old is not None:
        return old
    state = dict(kind="conversion", origin=origin, frame=a["frame"], schedule=schedule,
                 select=select, extension=delta, allowed=allowed, providers=routes, reply_provider=destination,
                 callbacks=[], issued=None, offer=None, answer=None, pending=None, next_slot=0, completed=None)
    conversion_packet(judgment(state, []))
    result = dict(op="install-conversion", status="installed", origin=origin, duplicate=False)
    store.new_branch(branch, state)
    store.event(branch, op="install-conversion", registration=registration, result=result)
    return result


def question(store, branch, state, kind, address):
    pending = state["pending"]
    if pending is None:
        slot = state["next_slot"]
        binding = [state["origin"], state["issued"] if kind == "flight" else state["frame"],
                   state["select"], state["extension"], state["schedule"]]
        q = dict(address, caller=store.world, branch=decimal_integer(branch), slot=slot, archive=digest(binding))
        pending = {"kind": kind, "question": q}
        state.update(pending=pending, next_slot=slot + 1)
        store.save(branch, state)
        store.event(branch, op="ask-" + kind, question=q)
    if pending["kind"] != kind or any(pending["question"][k] != v for k, v in address.items()):
        raise RuntimeError("conversion changed an outstanding question")
    return pending["question"]


def tick(store, branch, state):
    if state["completed"] is not None:
        return dict(state["completed"], duplicate=True)
    cut = growth.current_cut(store)
    facts, proofs = conversion_evidence.effective(store, branch, state, cut)
    decision = check(judgment(state, facts), kernel=store.kernel)
    status = decision["status"]
    result = dict(decision, op="conversion-" + status, cut_version=cut["version"], duplicate=False)
    if proofs:
        result["fact_proofs"] = proofs
    if status == "missing-facts":
        q = conversion_evidence.outstanding(store, branch, state, cut, result["missing_facts"])
        if q is not None:
            return dict(result, op="ask-fact" if q["claim"]["cases"] else "compose-fact", question=q)
    if status == "awaiting":
        case = result["missing"][0]
        pin = next((p for p in state["providers"] if p["case"] == case), None)
        if pin is None:
            return dict(result, unrouted=case)
        return dict(result, op="ask-callback", question=question(store, branch, state, "callback", pin))
    if status == "issued":
        if state["issued"] is None:
            state.update(issued=result["issued"], offer=result["offer"])
            store.save(branch, state)
            store.event(branch, op="conversion-issue", offer=state["offer"], cut_version=cut["version"])
        elif state["issued"] != result["issued"]:
            raise RuntimeError("reissue changed the frozen conversion frame")
        if state["reply_provider"] is None:
            return result
        pin = dict(state["reply_provider"], offer=state["offer"])
        return dict(result, op="ask-flight", question=question(store, branch, state, "flight", pin))
    if status == "returned":
        if state["answer"] is None or state["issued"] is None:
            raise RuntimeError("a conversion return requires a pinned answer to an issued frame")
        result.update(op="conversion-return", origin=state["origin"], ticket=state["answer"]["question"])
        state["completed"] = result
        store.save(branch, state)
        store.event(branch, **result)
    return result


def deliver(store, branch, state, kind, reply):
    if kind == "flight":
        fields(reply, ["question", "reply"])
    else:
        fields(reply, ["question", "callback"], ["run"])
    q = reply["question"]
    if not isinstance(q, dict) or (q.get("caller"), q.get("branch")) != (store.world, decimal_integer(branch)):
        raise ValueError("delivery belongs to another conversion resident")
    slot, encoded = decimal_text(nat(q["slot"])), packed(reply)
    old = store.db.execute("SELECT reply,outcome FROM conversion_deliveries WHERE branch=? AND slot=?",
                           (branch, slot)).fetchone()
    if old is not None:
        if old[0] != encoded:
            raise ValueError("conversion slot already settled with a different reply")
        return dict(json_words.loads(old[1]), duplicate=True)
    if packed(state["pending"]) != packed({"kind": kind, "question": q}):
        raise ValueError("delivery does not match this branch's outstanding conversion question")
    if q["world"] == store.world:
        producer = growth if kind == "callback" else conversion_replies
        if producer.recall(store, q["caller"], q["branch"], q["slot"]) != reply:
            raise ValueError("conversion reply has no corresponding local issuance")
    if kind == "callback":
        callback = reply["callback"]
        growth_branch(callback, state["schedule"])
        if callback["case"] != q["case"]:
            raise ValueError("callback supplies a different fresh case")
        state["callbacks"].append(growth.check_callback_run(store, reply))
    else:
        nat(reply["reply"])
        if state["issued"] is None or q["offer"] != state["offer"]:
            raise ValueError("reply was not requested by the issued conversion frame")
        state["answer"] = reply
    state["pending"] = None
    store.save(branch, state)
    store.event(branch, op="receive-" + kind, reply=reply)
    result = tick(store, branch, state)
    store.db.execute("INSERT INTO conversion_deliveries VALUES (?,?,?,?)", (branch, slot, encoded, packed(result)))
    return result


def handle(store, branch, state, req):
    op = req["op"]
    if op == "output":
        return state["completed"]
    if state["kind"] == "conversion-source":
        if op == "seal-conversion":
            return seal(store, branch, state, req["root"])
        if op == "tick":
            return dict(state["completed"], duplicate=True)
        raise ValueError("unknown conversion source operation")
    if op == "set-conversion-proof-rule":
        return conversion_evidence.configure(store, branch, state, req)
    if op == "conversion-origin":
        origin = state["origin"]
        return store.one("SELECT archive FROM conversion_archives WHERE world=? AND root=?",
                         decimal_text(origin["world"]), decimal_text(origin["root"]))
    if op in ("deliver-callback", "deliver-flight"):
        return deliver(store, branch, state, op.removeprefix("deliver-"), req["reply"])
    if op in ("tick", "callback-question", "flight-question", "fact-question"):
        result = tick(store, branch, state)
        if op != "tick" and result["op"] != "ask-" + op.removesuffix("-question"):
            raise ValueError("conversion is not issuing that question")
        return result
    if op == "route-callback":
        route, = provider_list(state["allowed"], [req["provider"]])
        if route not in state["providers"]:
            state["providers"] = provider_list(state["allowed"], [*state["providers"], route])
            store.save(branch, state)
            store.event(branch, op=op, provider=route)
        return True
    if op == "route-conversion-reply":
        pin = reply_pin(req["provider"])
        if state["reply_provider"] is None:
            state["reply_provider"] = pin
            store.save(branch, state)
            store.event(branch, op=op, provider=pin)
        elif state["reply_provider"] != pin:
            raise ValueError("conversion reply provider is already pinned")
        return True
    raise ValueError("unknown conversion operation")
