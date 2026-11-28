"""Owner-side history, portable evidence and live authority for guarded edits.

All entry points run inside Store.turn's transaction. The owner RPC publishes
histories, changes branch/key grants and delegates a particular open proposal
with ``allow-observer {branch, editor}``. A fresh proposal permits its holder
to change the clock. Giving another resident that right lets it change which
claims the protected write must satisfy, including selecting an empty fiber.
Grant, revoke and observer delegation are outside the resident language.

Refoliation replaces the current view. The historical view and the grant
captured at departure stay available for audit. Repair inquiries occupy their
own addressed slots and never introduce a lexical source binder.
"""
import json

if __package__:
    from . import foliation
    from .history_extension import check_extension, is_descendant
else:
    import foliation
    from history_extension import check_extension, is_descendant


SCHEMA = """
CREATE TABLE IF NOT EXISTS write_grants (
  actor TEXT NOT NULL, key TEXT NOT NULL, policy TEXT NOT NULL, PRIMARY KEY(actor,key)
);
CREATE TABLE IF NOT EXISTS guarded_targets (key TEXT PRIMARY KEY, record TEXT NOT NULL);
"""


def natural(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a natural number")
    return n


def numbers(data, length):
    if not isinstance(data, list) or len(data) != length:
        raise ValueError(f"expected {length} naturals")
    return [natural(n) for n in data]


def history(store, root):
    content = store.one("SELECT content FROM roots WHERE id=?", str(natural(root)))
    if content is None or content["kind"] != "history":
        raise ValueError("unknown history root")
    return content


def publish_history(store, request):
    root = natural(request["root"])
    raw_events, raw_edges = request["events"], request["edges"]
    if not isinstance(raw_events, list) or not isinstance(raw_edges, list):
        raise ValueError("history events and edges must be lists")
    events = []
    for raw in raw_events:
        keys = {"id", "time", "site", "group", "demand"}
        if not isinstance(raw, dict) or not keys <= raw.keys() <= keys | {"accepts"}:
            raise ValueError("malformed history event")
        event = {k: natural(raw[k]) for k in ("id", "time", "site", "group")}
        event["demand"] = numbers(raw["demand"], 5)
        if "accepts" in raw:
            if not isinstance(raw["accepts"], list):
                raise ValueError("accepts must be a list of distinct natural witnesses")
            allowed = [natural(w) for w in raw["accepts"]]
            if len(set(allowed)) != len(allowed):
                raise ValueError("duplicate accepted witness")
            event["accepts"] = allowed
        events.append(event)
    edges = [numbers(e, 2) for e in raw_edges]
    if len({tuple(e) for e in edges}) != len(edges):
        raise ValueError("duplicate causal edge")
    # The native guard checks vertex uniqueness, endpoint membership and a
    # strict time increase along every edge. A rejected DAG never gets a name.
    foliation.clock_cut(store.kernel, 0, [[e["id"], e["time"]] for e in events], edges)
    parent = request.get("parent")
    if parent is not None:
        parent = natural(parent)
        if parent == root:
            raise ValueError("history cannot be its own parent")
        source = history(store, parent)
        check_extension(source["events"], source["edges"], events, edges)
    content = dict(kind="history", parent=parent, events=events, edges=edges)
    existing = store.one("SELECT content FROM roots WHERE id=?", str(root))
    if existing is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (str(root), json.dumps(content)))
    elif existing != content:
        raise ValueError("immutable root already has different contents")
    return True


def target(store, key):
    return store.one("SELECT record FROM guarded_targets WHERE key=?", str(natural(key)))


def grant(store, actor, key):
    return store.one("SELECT policy FROM write_grants WHERE actor=? AND key=?", str(actor), str(key)) or {
        "epoch": 0, "active": False}


def change_grant(store, request):
    actor, key = natural(request["branch"]), natural(request["key"])
    policy = grant(store, actor, key)
    updated = {"epoch": policy["epoch"] + 1, "active": request["op"] == "grant"}
    store.db.execute("INSERT OR REPLACE INTO write_grants VALUES (?,?,?)",
                     (str(actor), str(key), json.dumps(updated)))
    store.event(str(actor), op=request["op"], key=key, **updated)
    return updated


def update_evidence(store, view, state, bits=None):
    facts = state["rows"] + state.get("evidence", [])
    demands = view["demands"]
    if bits is None:
        bits = foliation.evidence_bits(store.kernel, demands, facts)
    covered = [d for d, bit in zip(demands, bits) if bit]
    missing = [d for d, bit in zip(demands, bits) if not bit]
    # Retain the actual issued statement (ticket and all) behind each answer.
    by_claim = {tuple(row[3:]): row for row in reversed(facts)}
    by_query = {tuple(row[3:7]): row for row in reversed(facts)}
    contradicted = [d for d in missing if tuple(d[:4]) in by_query]
    return dict(view, covered=covered, missing=missing, contradicted=contradicted,
                open=[d for d in missing if tuple(d[:4]) not in by_query],
                witnesses=[by_claim[tuple(d)] for d in covered],
                counterevidence=[by_query[tuple(d[:4])] for d in contradicted],
                ready=all(bits) if view["quantifier"] == "all" else any(bits))


def observe(store, root, level, group, quantifier, view, ranks, cut, dag, state):
    members = foliation.clock_fiber(store.kernel, view, level, group, ranks,
                                    dag["edges"], dag["events"])
    # Keep the catalog order and multiplicity used by the wire theorem. A single
    # matching statement may serve several members that have the same demand.
    demands = [m[2:] for m in members]
    frame = dict(history=root, level=level, group=group, quantifier=quantifier, view=view,
                 ranks=ranks, cut=cut, members=[m[0] for m in members],
                 demands=demands)
    return update_evidence(store, frame, state)


def proposal_of(state):
    proposal = state.get("proposal")
    if proposal is None or proposal.get("outcome") is not None:
        raise ValueError("no open guarded proposal")
    return proposal


def stage(store, branch, state, step):
    from .guarded_holes import freeze_proposal
    if state.get("proposal") is not None and state["proposal"].get("outcome") is None:
        raise ValueError("branch already has an open proposal")
    root, key = step["history"], step["key"]
    dag = history(store, root)
    policy = grant(store, branch, key)
    if not policy["active"]:
        return {"op": "refused", "reason": "revoked"}
    ranks = [[e["id"], e["time"]] for e in dag["events"]]
    cut = foliation.clock_cut(store.kernel, step["level"], ranks, dag["edges"])
    view = observe(store, root, step["level"], step["group"], step["quantifier"],
                   step["view"], ranks, cut, dag, state)
    current = target(store, key)
    token = [store.world, int(branch), key, policy["epoch"]]
    base = current["version"] if current else 0
    captures = [state["rows"][index] for index in step["cite"]]
    proposal = dict(historical=view, current=view, key=key,
                    version=base, token=token, citations=captures, editors=[])
    if "query" in step:
        from . import query_regraft
        proposal["query"] = query_regraft.capture(store, step["query"])
    else:
        proposal["value"] = step["value"]
    if "witness_citations" in step:
        proposal["witness_citations"] = step["witness_citations"]
    freeze_proposal(state)
    state["proposal"] = proposal
    store.event(branch, op="stage", pc=state["pc"], proposal=proposal)
    state["pc"] += 1
    store.save(branch, state)
    return {"op": "stage", "historical": view, "token": token, "version": base}


def allow_observer(store, branch, state, editor):
    proposal = proposal_of(state)
    editor = natural(editor)
    if editor not in proposal["editors"]:
        proposal["editors"].append(editor)
        store.save(branch, state)
        store.event(branch, op="allow-observer", editor=editor, pc=state["pc"])
    return True


def refoliate(store, branch, state, step):
    from .guarded_holes import refresh_status
    destination = str(step["target"])
    receiver = state if branch == destination else store.state(destination)
    proposal = proposal_of(receiver)
    if branch != destination and int(branch) not in proposal["editors"]:
        raise ValueError("resident is not an authorized observer of this proposal")
    old = proposal["current"]
    root = step.get("history", old["history"])
    dag = history(store, root)
    if not is_descendant(old["history"], root, lambda r: history(store, r)["parent"]):
        raise ValueError("new history must descend from the current history")
    events = dag["events"]
    ranks, cut = foliation.rerank(store.kernel, step["rank"], state["rows"],
                                 events, old["ranks"], step["level"], dag["edges"])
    current = observe(store, root, step["level"], old["group"], old["quantifier"],
                      old["view"], ranks, cut, dag, receiver)
    proposal["current"] = current
    refresh_status(store, destination, receiver)
    citations = [state["rows"][i] for i in step["cite"]]
    # Keep the actual source and bound answers, so this clock calculation can be replayed.
    event = dict(op="view", actor=int(branch), pc=state["pc"],
                 source=state["program"][state["pc"]], citations=citations, current=current)
    if "witness_citations" in step:
        event["witness_citations"] = step["witness_citations"]
    store.event(destination, **event)
    store.event(branch, op="refoliate", target=int(destination), pc=state["pc"])
    if state is not receiver:
        store.save(destination, receiver)
    state["pc"] += 1
    store.save(branch, state)
    return {"op": "refoliate", "target": int(destination), "current": current}


def regraft(store, branch, state, step=None, *, check_authority_only=False):
    proposal = proposal_of(state)
    current = proposal["current"]
    key = proposal["key"]
    obj = target(store, key)
    version = obj["version"] if obj else 0
    policy = grant(store, branch, key)
    current_token = [store.world, int(branch), key, policy["epoch"]]
    code, bits = foliation.regraft_decision(store.kernel, proposal["token"], current_token,
                                      policy["active"], proposal["version"], version,
                                      current["quantifier"], current["demands"],
                                      state["rows"] + state.get("evidence", []))
    if check_authority_only and code in (0, 4):
        return None
    current = update_evidence(store, current, state, bits)
    proposal["current"] = current
    if code == 4:
        return {"op": "obligations", "quantifier": current["quantifier"],
                **{k: current[k] for k in ("missing", "open", "contradicted")}}
    step = {} if step is None else step
    query = None
    query_result = None
    if code == 0 and "query" in proposal:
        from . import query_regraft
        if "value" in step:
            raise ValueError("the staged query supplies the regraft payload")
        query_result, query = query_regraft.observe(store, proposal["query"])
        if query_result.get("op") == "await-query":
            return query_result
    if code == 0 and (query_result is None or query is not None):
        # Authority, view, version and proof commitments were read under this write lock.
        citations = proposal["citations"].copy()
        for row in current["witnesses"] + [state["rows"][i] for i in step.get("cite", [])]:
            if row not in citations:
                citations.append(row)
        claim = {name: current[name] for name in
                 ("history", "level", "view", "group", "quantifier", "ranks", "members", "demands")}
        value = query_result["value"] if query is not None else step.get("value", proposal["value"])
        record = dict(key=key, value=value, version=version + 1, actor=int(branch),
                      epoch=policy["epoch"], history=current["history"], claim=claim, citations=citations)
        proof_refs = proposal.get("witness_citations", []) + step.get("witness_citations", [])
        if proof_refs:
            record["witness_citations"] = proof_refs
        from . import escrow
        reason = escrow.settle(store, branch, state, record)
        if reason is None:
            if query is not None:
                from .environment_store import seal
                record["query"] = query_result["evidence"]
                seal(store, query, record["query"]["seal"])
            from .capsule_store import packed
            store.db.execute("INSERT OR REPLACE INTO guarded_targets VALUES (?,?)", (str(key), packed(record)))
            result = {"op": "regraft", "target": record}
            state["pc"] += 1
        else:
            result = dict(op="refused", reason=reason, key=key)
            state["conflict"] = result
    elif code == 0:
        result = dict(query_result, key=key)
        state["conflict"] = result
    else:
        reason = {1: "identity", 2: "revoked", 3: "version"}[code]
        result = dict(op="refused", reason=reason, key=key)
        state["conflict"] = result
    proposal["outcome"] = result
    store.event(branch, **result, checked=current_token, active=policy["active"],
                captured=proposal["token"], base=proposal["version"], observed=version)
    store.save(branch, state)
    return result


def refresh(store, state):
    proposal = state.get("proposal")
    if proposal is not None and proposal.get("outcome") is None:
        proposal["current"] = update_evidence(store, proposal["current"], state)


def request_evidence(store, branch, state, raw):
    demand = numbers(raw, 5)
    proposal = proposal_of(state)
    if state["pc"] >= len(state["program"]) or "regraft" not in state["program"][state["pc"]]:
        raise ValueError("regraft is not waiting for evidence")
    if state.get("witness_pending") is not None:
        raise ValueError("another question is pending")
    if state["pending"] is not None:
        if state.get("evidence_demand") == demand:
            return {"op": "ask", "question": state["pending"]}
        raise ValueError("another question is pending")
    current = proposal["current"]
    if current["ready"] or demand not in current["open"]:
        raise ValueError("demand is not an unanswered current obligation")
    slot = state.get("next_slot", len(state["rows"]))
    question = [store.world, int(branch), slot, *demand[:4]]
    state.update(next_slot=slot + 1, pending=question, evidence_demand=demand)
    store.event(branch, op="request-evidence", pc=state["pc"], question=question, demand=demand)
    store.save(branch, state)
    return {"op": "ask", "question": question}
