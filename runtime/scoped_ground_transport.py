"""Project previously admitted Candle rows and request the remaining rows of a parked return."""

from calculus.notation import fields, nat
from . import json_words, scoped_ground, scoped_ground_candle, scoped_ground_origins, scoped_store
from .capsule_store import packed
from .language import decimal_text
from .vat import Refused


SCHEMA = """
CREATE TABLE IF NOT EXISTS scoped_ground_transports (
    branch TEXT NOT NULL, slot INTEGER NOT NULL, job TEXT NOT NULL,
    PRIMARY KEY(branch,slot)
);
"""


def prepare(store, req):
    fields(req, ["op", "branch", "ticket", "fact"], ["bank"])
    branch = decimal_text(nat(req["branch"]))
    state = store.state(branch)
    fact = req["fact"]
    target = scoped_ground.issued_subject(store, branch, state, req["ticket"], fact)
    donor = {k: target[k] for k in ("world", "root")}
    available = scoped_ground_origins.eligible(store, branch, state, fact, donor)
    maps = scoped_ground.rule_for(state["live_policy"], fact[:2]).get("row_maps", [])
    explicit = "bank" in req
    if explicit:
        from . import scoped_supports
        available = scoped_supports.selected(target, available, maps, req["bank"])
    selected, _, missing = scoped_ground_candle.plan(target, available, row_maps=maps)
    scope = scoped_ground_candle.delta_scope(target, selected, row_maps=maps, pin_proofs=explicit)
    claim = {"scope": scope, "cases": missing}
    question, fresh = scoped_ground.reserve(store, branch, dict(target, claim=claim))
    if not fresh:
        return question
    slot = question["slot"]
    # Older exact projections may already have produced an observable trace gap.
    # Record this choice at issue so replay preserves those earlier results.
    job = {"derivation_format": scoped_ground_origins.EDGE_FORMAT, "revision": len(state["image"]["turns"]),
           "target": target, "sources": selected, "question": question}
    if explicit:
        job["pin_proofs"] = True
    if maps:
        job["row_maps"] = maps
    store.db.execute("INSERT INTO scoped_ground_transports(branch,slot,job) VALUES (?,?,?)", (branch, slot, packed(job)))
    store.event(branch, op=req["op"], slot=slot, claim=target["claim"], question=question)
    return question


def _current(store, branch, slot, donor, reply):
    entry = store.db.execute(
        "SELECT t.job,o.result,o.reply FROM scoped_ground_transports t JOIN scoped_ground_offers o "
        "ON o.branch=t.branch AND o.slot=t.slot WHERE t.branch=? AND t.slot=?", (branch, slot)).fetchone()
    if entry is None:
        raise Refused("unknown scoped proof transport")
    job = json_words.loads(entry[0])
    q, target = job["question"], job["target"]
    if q["world"] != donor:
        raise Refused("scoped proof transport addresses a different donor")
    if q["claim"]["cases"]:
        fields(reply, ["question", "witness", "proof"])
        if packed(reply["question"]) != packed(q):
            raise Refused("scoped transport requires the exact issued residual reply")
    elif reply is not None:
        raise Refused("a fully covered scoped transport takes no donor reply")
    state = store.state(branch)
    scope = target["claim"]["scope"]
    if state["epoch"] != scope[4]:
        raise Refused("the receiving authority changed after the proof was requested")
    if entry[1] is not None:
        if packed(reply) != entry[2]:
            raise Refused("a different residual reply already settled this transport")
        return state, job, dict(json_words.loads(entry[1]), duplicate=True)
    current = scoped_ground._subject(store, branch, state, scope[7:10])
    if packed(current) != packed(target):
        raise Refused("the parked return or its receiving rule has changed")
    return state, job, None


def receive(store, req):
    fields(req, ["op", "branch", "slot", "world", "reply"])
    branch, slot, reply = decimal_text(nat(req["branch"])), nat(req["slot"]), req["reply"]
    donor = nat(req["world"])
    with store.transaction(read=True):
        state, job, prior = _current(store, branch, slot, donor, reply)
        if prior is not None:
            return prior

    # An unchanged table can still belong to a revoked call, return, or edition.
    # Replay the actual parked turn under the current grants. Only step-scoped
    # spends local policy state or publishes return traffic.
    scoped_ground.check_return_authority(store, state, branch=branch)
    if reply is not None and reply["witness"] is None:
        if reply["proof"] is not None:
            raise Refused("a negative donor reply cannot carry a proof")
        proof = None
    else:
        proof = scoped_ground_candle.compose(job["target"], job["sources"], reply, row_maps=job.get("row_maps"),
                                            pin_proofs=job.get("pin_proofs", False))
    claim = job["target"]["claim"]
    fact = claim["scope"][7:10]
    requested = [label for label, _ in job["question"]["claim"]["cases"]]
    requested_labels = set(requested)
    with store.transaction():
        state, _, prior = _current(store, branch, slot, donor, reply)
        if prior is not None:
            return prior
        if proof is not None:
            scoped_ground.deposit(state, fact)
            store.save(branch, state)
        result = {"status": "ground-admitted" if proof is not None else "ground-unavailable", "fact": fact,
                  "claim": claim, "proof": proof, "event_sha256": proof["event_sha256"] if proof else None,
                  "reused": [label for label, _ in claim["cases"] if label not in requested_labels],
                  "requested": requested, "ticket": scoped_store.ticket(store, branch, state), "duplicate": False}
        if job.get("pin_proofs"):
            result["origins"] = [scoped_ground_origins._receipt_id(source) for source in job["sources"]]
        store.db.execute("UPDATE scoped_ground_offers SET reply=?,result=? WHERE branch=? AND slot=?",
                         (packed(reply), packed(result), branch, slot))
        store.event(branch, op=req["op"], slot=slot, status=result["status"],
                    event_sha256=result["event_sha256"], ticket=result["ticket"])
        return result
