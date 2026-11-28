"""Durable grow-request residents and addressed callback code in a trusted mesh.

The compiled judgment decides which case is missing and whether the selected
continuation may run. The owner binds that decision to a local fact cut inside
the same transaction as its return. The producer seals code at an immutable root.
"""
import hashlib

from calculus.check import check, fields, growth_branch, nat, packet, profile, sequence
from . import capsule_evidence, json_words
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS growth_cuts (
  version TEXT PRIMARY KEY, facts TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS callback_deliveries (
  branch TEXT NOT NULL, slot TEXT NOT NULL, reply TEXT NOT NULL, outcome TEXT NOT NULL,
  PRIMARY KEY (branch, slot)
);
"""


def packed(value):
    return json_words.dumps(value, sort_keys=True)


def current_cut(store, version=None):
    if version is None:
        row = store.db.execute("SELECT version,facts FROM growth_cuts ORDER BY rowid DESC LIMIT 1").fetchone()
    else:
        row = store.db.execute("SELECT version,facts FROM growth_cuts WHERE version=?",
                               (decimal_text(nat(version)),)).fetchone()
    if row:
        return {"version": decimal_integer(row[0]), "facts": json_words.loads(row[1])}
    if version in (None, 0):
        return {"version": 0, "facts": []}
    raise ValueError("unknown growth fact cut")


def change_cut(store, request):
    if set(request) == {"op"}:
        return current_cut(store)
    if set(request) == {"op", "version"}:
        return current_cut(store, nat(request["version"]))
    fields(request, ["op", "version", "facts"])
    expected, facts = nat(request["version"]), request["facts"]
    profile(facts)
    facts = [list(row) for row in sorted(set(map(tuple, facts)))]
    cut = current_cut(store)
    if expected < cut["version"]:
        issued = current_cut(store, expected + 1)
        if issued["facts"] == facts:
            return issued
    if expected != cut["version"]:
        raise ValueError("growth fact cut has changed")
    store.db.execute("INSERT INTO growth_cuts VALUES (?,?)", (decimal_text(expected + 1), packed(facts)))
    return {"version": expected + 1, "facts": facts}


def publish(store, root, callbacks, *, run=None):
    root = decimal_text(nat(root))
    rows = sequence(callbacks, "callbacks")
    for row in rows:
        growth_branch(row, "exact")
    if len({row["case"] for row in rows}) != len(rows):
        raise ValueError("duplicate callback case in publication")
    content = {"kind": "callbacks", "callbacks": sorted(rows, key=lambda row: row["case"])}
    if run is not None:
        content["run"] = run
    existing = store.one("SELECT content FROM roots WHERE id=?", root)
    if existing is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, packed(content)))
    elif existing != content:
        raise ValueError("immutable root already has different contents")
    return True


def callback_from_run(store, run, case):
    """Replay the historical query program, then select its open callback."""
    fields(run, ["world", "branch", "cut_version", "program", "entry", "prefix", "raw_prefix",
                 "charts", "grants", "terminal", "arms"], ["origin", "evidence"])
    for key in ("world", "branch", "cut_version"):
        nat(run[key])
    # A query can be asked more than once. The read model has one physical
    # fact for the key, while the logical clock keeps every observation.
    observed = dict.fromkeys(map(tuple, sequence(run["raw_prefix"], "physical history")))
    facts = [list(row) for row in observed]
    for offer in sequence(run.get("evidence", []), "historical capsule offers"):
        capsule_evidence.check_offer(store, offer)
        if tuple(offer["row"]) not in observed:
            raise ValueError("historical offer supplied an unobserved row")
    receipt = check({"op": "resume-capsule", "program": run["program"], "entry": run["entry"],
                     "prefix": run["prefix"], "facts": facts, "grants": run["grants"],
                     "charts": run["charts"], "budget": 0}, kernel=store.kernel)
    labels = ["status", "value"] + (["grant"] if receipt["status"] == "wrote" else [])
    if (receipt["status"] not in ("value", "wrote") or receipt["prefix"] != run["prefix"]
            or receipt["raw_prefix"] != run["raw_prefix"]
            or {k: receipt[k] for k in labels} != run["terminal"]):
        raise ValueError("callback origin does not replay its terminal observation")

    arms = {}
    for arm in sequence(run["arms"], "callback arms"):
        fields(arm, ["value", "term"])
        value = nat(arm["value"])
        growth_branch({"case": case, "clock": [], "term": arm["term"]}, "exact")
        if value in arms:
            raise ValueError("callback arms must name distinct return values")
        arms[value] = arm["term"]
    if receipt["value"] not in arms:
        raise ValueError("callback has no arm for the resident's terminal value")
    return {"case": case, "clock": ["swap" if bit else "idle" for _, _, bit in receipt["prefix"]],
            "term": arms[receipt["value"]]}


def publish_run(store, req):
    fields(req, ["op", "root", "branch", "case", "arms"])
    branch, case = nat(req["branch"]), nat(req["case"])
    state = store.state(decimal_text(branch))
    completed = state.get("completed")
    if state.get("kind") != "capsule" or not completed or completed["status"] not in ("value", "wrote"):
        raise ValueError("run callback requires a completed query capsule")
    cut = capsule_evidence.cut(store, {"op": "capsule-cut", "version": completed["cut_version"]})
    terminal = {k: completed[k] for k in ("status", "value", "grant") if k in completed}
    grants = []
    if terminal["status"] == "wrote":
        if terminal["grant"] not in cut["grants"]:
            raise ValueError("missing historical grant at the callback origin")
        grants = [terminal["grant"]]
    run = dict(world=store.world, branch=branch, cut_version=cut["version"], program=state["program"],
               entry=state["entry"], prefix=state["prefix"], raw_prefix=state.get("raw_prefix", state["prefix"]),
               charts=cut["charts"], grants=grants, terminal=terminal, arms=req["arms"],
               origin=state["origin"], evidence=state["evidence"])
    row = callback_from_run(store, run, case)
    return publish(store, req["root"], [row], run=run)


def check_callback_run(store, reply):
    callback = reply["callback"]
    if "run" not in reply:
        return callback
    run, q = reply["run"], reply["question"]
    if run["world"] != q["world"] or callback_from_run(store, run, q["case"]) != callback:
        raise ValueError("delivered callback does not follow from its donor's run")
    # Each observed answer closed its own step. Authoring a single unordered
    # block here would let an exchange schedule rewrite a completed history.
    return dict(callback, clock=[[step] for step in callback["clock"]])


def provider_list(store, source, providers):
    routes = {}
    for provider in sequence(providers, "providers"):
        fields(provider, ["case", "world", "root"])
        case, world, root = (nat(provider[k]) for k in ("case", "world", "root"))
        if case in routes or world == store.world or case not in source["fresh"]:
            raise ValueError("expected one remote provider for each routed fresh case")
        routes[case] = {"case": case, "world": world, "root": root}
    return [routes[case] for case in sorted(routes)]


def route(store, branch, state, provider):
    if any(packed(provider) == packed(route) for route in state["providers"]):
        return True
    state["providers"] = provider_list(store, state["request"], [*state["providers"], provider])
    store.save(branch, state)
    store.event(branch, op="route-callback", provider=provider)
    return True


def archive(store, branch, request, providers):
    if not isinstance(request, dict) or request.get("op") != "grow-request":
        raise ValueError("expected a grow-request archive")
    if "facts" in request or request.get("donors", []) != []:
        raise ValueError("owner supplies the fact cut and obtains donations from their producer")
    source = dict(request, donors=[])
    packet(source)
    providers = provider_list(store, source, providers)
    first = store.one("SELECT event FROM journal WHERE branch=? ORDER BY sequence LIMIT 1", branch)
    registration = {"op": "archive-growth", "request": source, "providers": providers}
    if first is not None:
        if first == registration:
            return True
        raise ValueError("branch id in use")
    state = {"kind": "grow-request", "request": source, "providers": providers,
             "callbacks": [], "next_slot": 0, "pending": None, "completed": None, "parent": None}
    store.new_branch(branch, state)
    store.event(branch, **registration)
    return True


def at_cut(store, state):
    cut = current_cut(store)
    request = dict(state["request"], facts=cut["facts"], donors=state["callbacks"])
    return dict(check(request, kernel=store.kernel), cut_version=cut["version"])


def repair(store, state, child_state, replacement):
    case = replacement["case"]
    if state["completed"] is not None:
        raise ValueError("cannot replace a callback after completion")
    if any(fresh == case for _, fresh in state["request"].get("inherit", [])):
        raise ValueError("cannot replace a source-inherited callback")
    if not any(row["case"] == case for row in state["callbacks"]):
        raise ValueError("only a delivered callback can be replaced")
    decision = at_cut(store, state)
    if decision["status"] != "conflict" or decision["seam"][1] != case:
        raise ValueError("the current judgment has no failing seam for that callback")
    previous = next(route for route in state["providers"] if route["case"] == case)
    if replacement == previous:
        raise ValueError("repair needs a different immutable publication")
    child_state["providers"] = [replacement if route["case"] == case else route
                                for route in state["providers"]]
    child_state["callbacks"] = [row for row in state["callbacks"] if row["case"] != case]
    return {"from": previous, "to": replacement, "seam": decision["seam"],
            "cut_version": decision["cut_version"]}


def fork(store, branch, state, req):
    fields(req, ["op", "branch", "child"], ["select", "replace-callback"])
    if "select" in req and "replace-callback" in req:
        raise ValueError("a callback repair preserves its parent's selection")
    child = decimal_text(nat(req["child"]))
    source = dict(state["request"])
    if "select" in req:
        source["select"] = req["select"]
        packet(source)
    parent_id = decimal_integer(branch)
    seq, = store.db.execute("SELECT MAX(sequence) FROM journal WHERE branch=?", (branch,)).fetchone()
    parent = {"branch": parent_id, "sequence": seq}
    # Received code may be carried. The child needs its own current-cut decision
    # and any future outstanding question must belong to this branch.
    copy = dict(state, request=source, pending=None, next_slot=0, completed=None, parent=parent)
    event = {"op": "fork", "parent": parent, "select": source.get("select")}
    if "replace-callback" in req:
        replacement, = provider_list(store, source, [req["replace-callback"]])
        first = store.one("SELECT event FROM journal WHERE branch=? ORDER BY sequence LIMIT 1", child)
        if first is not None:
            if (first.get("op") == "fork" and first["parent"]["branch"] == parent_id
                    and first.get("repair", {}).get("to") == replacement):
                return True
            raise ValueError("branch id in use")
        event["repair"] = repair(store, state, copy, replacement)
    store.new_branch(child, copy)
    store.event(child, **event)
    return True


def tick(store, branch, state):
    if state["completed"] is not None:
        return dict(state["completed"], duplicate=True)
    source = state["request"]
    result = dict(at_cut(store, state), duplicate=False)
    status = result["status"]
    if status == "awaiting":
        case = result["missing"][0]
        q = state["pending"]
        if q is None:
            provider = next((route for route in state["providers"] if route["case"] == case), None)
            if provider is None:
                return dict(result, op="growth-awaiting", unrouted=case)
            q = dict(provider, caller=store.world, branch=decimal_integer(branch), slot=state["next_slot"],
                     archive=hashlib.sha256(packed(source).encode()).hexdigest())
            state.update(pending=q, next_slot=q["slot"] + 1)
            store.save(branch, state)
            store.event(branch, op="ask-callback", question=q)
        if q["case"] != case:
            raise RuntimeError("growth judgment changed a live callback address")
        return dict(result, op="ask-callback", question=q)
    if status in ("ready", "returned"):
        result["op"] = "growth-return" if status == "returned" else "growth-ready"
        state["completed"] = result
        store.save(branch, state)
        store.event(branch, **result)
    else:
        result["op"] = "growth-" + status
    return result


def callback_intent(caller, branch, slot):
    return packed(["callback", nat(caller), nat(branch), nat(slot)])


def recall(store, caller, branch, slot):
    return store.one("SELECT statement FROM answers WHERE intent=?", callback_intent(caller, branch, slot))


def answer(store, question):
    fields(question, ["caller", "branch", "slot", "archive", "world", "root", "case"])
    for key in question.keys() - {"archive"}:
        nat(question[key])
    if question["world"] != store.world:
        raise ValueError("callback addressed to another producer")
    digest = question["archive"]
    if not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
        raise ValueError("invalid callback archive digest")
    intent = callback_intent(question["caller"], question["branch"], question["slot"])
    old = store.one("SELECT statement FROM answers WHERE intent=?", intent)
    if old is not None:
        if old["question"] != question:
            raise ValueError("callback slot already names another question")
        return old
    if question["caller"] == store.world:
        caller = store.state(decimal_text(question["branch"]))
        if caller.get("kind") != "conversion" or caller["pending"] != {"kind": "callback", "question": question}:
            raise ValueError("local callback does not match an issued conversion question")
    root = store.one("SELECT content FROM roots WHERE id=?", decimal_text(question["root"]))
    if root is None or root["kind"] != "callbacks":
        raise ValueError("unknown callback publication")
    callback = next((row for row in root["callbacks"] if row["case"] == question["case"]), None)
    if callback is None:
        raise ValueError("no such case in pinned callback publication")
    reply = {"question": question, "callback": callback}
    if "run" in root:
        reply["run"] = root["run"]
    store.db.execute("INSERT INTO answers VALUES (?,?)", (intent, packed(reply)))
    return reply


def deliver(store, branch, state, reply):
    fields(reply, ["question", "callback"], ["run"])
    q = reply["question"]
    if not isinstance(q, dict) or (q.get("caller"), q.get("branch")) != (store.world, decimal_integer(branch)):
        raise ValueError("callback reply belongs to another owner or branch")
    slot = decimal_text(nat(q["slot"]))
    old = store.db.execute("SELECT reply,outcome FROM callback_deliveries WHERE branch=? AND slot=?",
                           (branch, slot)).fetchone()
    if old is not None:
        if old[0] != packed(reply):
            raise ValueError("callback slot already settled with a different reply")
        return dict(json_words.loads(old[1]), duplicate=True)
    if state["pending"] is None or packed(q) != packed(state["pending"]):
        raise ValueError("callback reply does not match an outstanding question")
    callback = reply["callback"]
    growth_branch(callback, state["request"].get("schedule", "exact"))
    if callback["case"] != q["case"]:
        raise ValueError("callback supplies the wrong fresh case")
    state["callbacks"].append(check_callback_run(store, reply))
    state["pending"] = None
    store.save(branch, state)
    store.event(branch, op="receive-callback", question=q)
    result = tick(store, branch, state)
    store.db.execute("INSERT INTO callback_deliveries VALUES (?,?,?,?)",
                     (branch, slot, packed(reply), packed(result)))
    return result
