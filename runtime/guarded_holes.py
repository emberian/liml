"""Receiving side of an addressed, recheckable common-witness hole.

A source binder names a hole. Every successful fill stays in the journal.
Reads resolve its current filling, so refreshing a stale proof never rewinds
the program or repeats an earlier effect. SQLite serializes the final claim
comparison and the mutation, but never holds the writer lock for Candle.
"""
import json

from . import foliation, foliation_store, language
from .witness_claim import make_claim, scope_words


SCHEMA = """
CREATE TABLE IF NOT EXISTS witness_deliveries (
  branch TEXT NOT NULL, slot TEXT NOT NULL, reply TEXT NOT NULL, result TEXT NOT NULL,
  PRIMARY KEY(branch,slot)
);
CREATE TABLE IF NOT EXISTS retired_witness_requests (
  branch TEXT NOT NULL, slot TEXT NOT NULL, hole INTEGER NOT NULL, question TEXT NOT NULL,
  PRIMARY KEY(branch, slot)
);
"""


def canonical(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True, allow_nan=False)


def values(state):
    return [h["fill"]["witness"] for h in state.get("holes", []) if h.get("fill") is not None]


def citations(state, indices):
    results = []
    for index in indices:
        fill = state["holes"][index]["fill"]
        q = fill["question"]
        results.append(dict(hole=index, caller=q["caller"], branch=q["branch"], slot=q["slot"],
                            witness=fill["witness"], event_sha256=fill["event_sha256"]))
    return results


def dependencies(state, indices):
    """Every edge points to an earlier lexical binder, hence sorted order suffices."""
    found = set()
    todo = list(indices)
    while todo:
        index = todo.pop()
        if index not in found:
            found.add(index)
            todo.extend(state["holes"][index]["reads"])
    return sorted(found)


def address(store, branch, state, index):
    hole = state["holes"][index]
    proposal = state["proposal"]
    if index in proposal.get("holes", []):
        view = proposal["current"]
    else:
        view = hole["closed_view"]
    dag = foliation_store.history(store, view["history"])
    # Re-evaluate at the declaration's lexical scope. Later ordinary answers
    # cannot enter, while a renewed earlier hole may change this destination.
    step = language.plan(state["program"], state["rows"][:hole["row_depth"]], hole["pc"], {},
                         store.kernel, witnesses=values(state)[:index])
    claim = make_claim(store.kernel, store.world, int(branch), step["anchor"], view, dag)
    return {"world": step["world"], "root": step["root"], "claim": claim}


def same_address(q, addr):
    return all(q[key] == value for key, value in addr.items())


def usable(store, hole, addr):
    fill = hole.get("fill")
    if fill is None:
        return False
    prior = fill["question"]
    claim = addr["claim"]
    if prior["world"] != addr["world"] or prior["root"] != addr["root"]:
        return False
    return foliation.common_witness(store.kernel, fill["witness"], scope_words(prior["claim"]),
                                    scope_words(claim), claim["cases"]) == 0


def refresh_status(store, branch, state):
    """Refresh inspectable status without settling or replacing an outstanding call."""
    statuses = {}
    for i, hole in enumerate(state.get("holes", [])):
        addr = address(store, branch, state, i)
        deps_ok = all(statuses[j] for j in hole["reads"])
        statuses[i] = deps_ok and usable(store, hole, addr)
        pending = state.get("witness_pending")
        if pending is not None and pending["hole"] == i:
            hole["status"] = "waiting" if deps_ok and same_address(pending["question"], addr) else "stale"
        elif statuses[i]:
            hole["status"] = "filled"
        elif not addr["claim"]["cases"] or hole.get("no_offer") == addr:
            hole["status"] = "blocked"
        else:
            hole["status"] = "open"


def freeze_proposal(state):
    """A later stage gets its own clock. Earlier binders keep their final view."""
    proposal = state.get("proposal") or {}
    for index in proposal.get("holes", []):
        state["holes"][index]["closed_view"] = {
            key: proposal["current"][key] for key in
            ("history", "ranks", "cut", "view", "group", "level", "quantifier", "members")}


def inputs_current(store, branch, state, index):
    return all(usable(store, state["holes"][j], address(store, branch, state, j))
               for j in dependencies(state, state["holes"][index]["reads"]))


def retire_pending(store, branch, state, reason):
    pending = state["witness_pending"]
    index, q = pending["hole"], pending["question"]
    store.db.execute("INSERT INTO retired_witness_requests VALUES (?,?,?,?)",
                     (branch, str(q["slot"]), index, canonical(q)))
    state["holes"][index]["status"] = "open"
    state["witness_pending"] = None
    store.event(branch, op="retire-witness", reason=reason, hole=index, question=q, pc=state["pc"])
    store.save(branch, state)


def resume_pending(store, branch, state):
    """Retire a displaced address even if the original provider never answers."""
    pending = state["witness_pending"]
    index, q = pending["hole"], pending["question"]
    if (inputs_current(store, branch, state, index) and
            same_address(q, address(store, branch, state, index))):
        return {"op": "ask-witness", "question": q}
    retire_pending(store, branch, state, "scope")
    return None


def open_hole(store, branch, state, step):
    proposal = foliation_store.proposal_of(state)
    if step["world"] == store.world:
        raise ValueError("the witness provider must be another vat")
    holes = state.setdefault("holes", [])
    if holes and holes[-1]["pc"] == state["pc"]:
        index = len(holes) - 1
    else:
        index = len(holes)
        hole = dict(pc=state["pc"], status="open", fill=None, row_depth=len(state["rows"]),
                    reads=step.get("witness_reads", []))
        holes.append(hole)
        proposal.setdefault("holes", []).append(index)
        refs = [state["rows"][i] for i in step["cite"]]
        store.event(branch, op="open-witness", hole=index, pc=state["pc"], anchor=step["anchor"],
                    provider=step["world"], root=step["root"], citations=refs,
                    witness_citations=citations(state, step.get("witness_reads", [])))
        store.save(branch, state)
    return require_current(store, branch, state, [index])


def require_current(store, branch, state, indices):
    """Check every consumed hole under this turn's SQLite snapshot."""
    for index in dependencies(state, indices):
        hole = state["holes"][index]
        addr = address(store, branch, state, index)
        if usable(store, hole, addr):
            continue
        claim = addr["claim"]
        if addr["world"] == store.world:
            raise ValueError("the witness provider must be another vat")
        if not claim["cases"]:
            hole["status"] = "blocked"
            store.save(branch, state)
            return dict(op="witness-blocked", reason="hidden-anchor", hole=index, claim=claim)
        if hole.get("no_offer") == addr:
            return dict(op="witness-blocked", reason="no-offer", hole=index, claim=claim)
        slot = state.get("next_slot", len(state["rows"]))
        question = dict(caller=store.world, branch=int(branch), slot=slot, **addr)
        state.update(next_slot=slot + 1, witness_pending={"hole": index, "question": question})
        hole["status"] = "waiting"
        source = state["program"][hole["pc"]]["await-common"]
        store.event(branch, op="ask-witness", hole=index, question=question, pc=state["pc"],
                    declaration_pc=hole["pc"], citations=[state["rows"][i] for i in source["cite"]],
                    witness_citations=citations(state, hole["reads"]))
        store.save(branch, state)
        return {"op": "ask-witness", "question": question}
    return None


def previous_delivery(store, branch, reply):
    q = reply["question"]
    key = (branch, str(q["slot"]))
    row = store.db.execute("SELECT reply,result FROM witness_deliveries WHERE branch=? AND slot=?",
                           key).fetchone()
    if row is None:
        return None
    if canonical(reply) != row[0]:
        raise ValueError("witness slot already settled with another reply")
    return dict(json.loads(row[1]), duplicate=True)


def addressed_request(store, branch, state, q):
    pending = state.get("witness_pending")
    encoded = canonical(q)
    if pending is not None and canonical(pending["question"]) == encoded:
        return pending["hole"], pending["question"], False
    row = store.db.execute("SELECT hole,question FROM retired_witness_requests WHERE branch=? AND slot=?",
                           (branch, str(q["slot"]))).fetchone()
    if row is not None and row[1] == encoded:
        return row[0], json.loads(row[1]), True
    raise ValueError("witness reply does not match an issued question")


def deliver(store, branch, reply):
    from candle.common import verify
    if not isinstance(reply, dict) or set(reply) != {"question", "witness", "proof"}:
        raise ValueError("expected an addressed witness reply and its proof")
    q = reply["question"]
    if not isinstance(q, dict) or not all(type(q.get(f)) is int and q[f] >= 0
                                          for f in ("caller", "branch", "slot")):
        raise ValueError("invalid witness ticket")
    if (q["caller"], str(q["branch"])) != (store.world, branch):
        raise ValueError("witness belongs to another caller or branch")
    witness, proof = reply["witness"], reply["proof"]
    if (witness is None) != (proof is None):
        raise ValueError("a witness and its proof must travel together")
    if witness is not None and (type(witness) is not int or witness < 0 or not isinstance(proof, dict)):
        raise ValueError("malformed witness or proof")
    # A trusted route may redeliver a complete old ticket. An exact duplicate
    # returns its former result without disturbing a more recent pending slot.
    with store.transaction(read=True):
        known = previous_delivery(store, branch, reply)
        if known:
            return known
        _, expected, _ = addressed_request(store, branch, store.state(branch), q)
        old = expected["claim"]
    digest = None if witness is None else verify(old["scope"], old["cases"], witness, proof)
    with store.transaction():
        known = previous_delivery(store, branch, reply)
        if known:
            return known
        state = store.state(branch)
        index, _, retired = addressed_request(store, branch, state, q)
        hole = state["holes"][index]
        addr = address(store, branch, state, index)
        live = addr["claim"]
        deps_ok = inputs_current(store, branch, state, index)
        code = None if witness is None else foliation.common_witness(
            store.kernel, witness, scope_words(old), scope_words(live), live["cases"])
        if retired:
            # This request lost the right to fill the hole when another tick
            # retired it, even if a later observer restores its exact old cut.
            result = dict(op="witness-stale", reason="superseded", hole=index, claim=live)
        elif not deps_ok or not same_address(q, addr):
            result = dict(op="witness-stale", reason="scope", hole=index, claim=live)
            hole["status"] = "open"
        elif witness is None:
            result = dict(op="witness-blocked", reason="no-offer", hole=index, claim=live)
            hole.update(status="blocked", no_offer=addr)
        else:
            if code:
                raise ValueError(f"current witness rejected by the native checker ({code})")
            hole.update(status="filled", fill={**reply, "event_sha256": digest})
            hole.pop("no_offer", None)
            if state["pc"] == hole["pc"]:
                state["pc"] += 1
            result = dict(op="witness-filled", hole=index, witness=witness, event_sha256=digest)
        if not retired:
            state["witness_pending"] = None
        store.db.execute("INSERT INTO witness_deliveries VALUES (?,?,?,?)",
                         (branch, str(q["slot"]), canonical(reply), canonical(result)))
        store.event(branch, **result, question=q, witness_value=witness, certificate=proof,
                    verified_event=digest, pc=state["pc"])
        store.save(branch, state)
        return dict(result, duplicate=False)
