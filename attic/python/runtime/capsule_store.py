"""Custody and enactment of replayable query programs in a trusted vat.

The worker replays the complete logical prefix on each decision. A frozen
publication also carries the physical observations and pinned offers from its
last admitted cut, so a different custodian can decide how to read them.
"""
import hashlib

from calculus.capsule import observation_words, program_words, run_capsule
from calculus.methods import compile_pair
from calculus.clockview import physical_key, raw_prefix, validate_charts
from calculus.notation import fields, nat, sequence
from . import capsule_evidence as evidence, json_words
from .language import decimal_integer, decimal_text

SCHEMA = """
CREATE TABLE IF NOT EXISTS capsule_imports (
  world TEXT NOT NULL, root TEXT NOT NULL, archive TEXT NOT NULL, PRIMARY KEY(world,root)
);
CREATE TABLE IF NOT EXISTS capsule_intents (
  branch TEXT NOT NULL, slot TEXT NOT NULL, question TEXT NOT NULL, reply TEXT, outcome TEXT,
  PRIMARY KEY(branch,slot)
);
"""
REPLAY_FAILURE = ("bad", "stale", "edit")


def packed(value):
    return json_words.dumps(value, sort_keys=True)


def digest(value):
    return hashlib.sha256(packed(value).encode("utf-8")).hexdigest()


def first_event(store, branch):
    return store.one("SELECT event FROM journal WHERE branch=? ORDER BY sequence LIMIT 1", branch)


def state_of(program, entry, prefix, raw_prefix, offers, origin, proposed):
    return {"kind": "capsule", "program": program, "proposed": proposed, "entry": entry,
            "prefix": prefix, "raw_prefix": raw_prefix, "evidence": offers, "origin": origin,
            "pending": None, "next_slot": 0, "completed": None, "parent": None}


def program_pair(state):
    old = state["program"]
    return old, state["proposed"] if state["proposed"] is not None else old


def current(store, state, budget):
    cut = evidence.cut(store, {"op": "capsule-cut"})
    facts = evidence.facts(store, cut)
    options = {"charts": cut["charts"]} if cut.get("charts") else {}
    decision = run_capsule(*program_pair(state), state["entry"], state["prefix"], facts,
                           cut["grants"], nat(budget), kernel=store.kernel, **options)
    return cut, facts, dict(decision, cut_version=cut["version"], duplicate=False)


def checkpoint(store, state, cut, result):
    """Admit code after replaying its archived prefix; subsequent reads use the revision."""
    if result["status"] in REPLAY_FAILURE:
        return
    state["checkpoint"] = {"world": store.world, "version": cut["version"], "charts": cut.get("charts", [])}
    state["prefix"] = result["prefix"]
    state["raw_prefix"] = result.get("raw_prefix", result["prefix"])
    rows = set(map(tuple, state["raw_prefix"]))
    offers = [offer for offer in state["evidence"] if tuple(offer["row"]) in rows]
    for offer in evidence.evidence(store, cut, state["raw_prefix"]):
        if offer not in offers:
            offers.append(offer)
    state["evidence"] = offers
    if state["proposed"] is not None:
        state["program"], state["proposed"] = state["proposed"], None


def registration(store, branch, descriptor):
    first = first_event(store, branch)
    if first is None:
        return None
    if first.get("registration") != descriptor:
        raise ValueError("branch id already has a different registration")
    return dict(first["admission"], duplicate=True)


def initialize(store, branch, state, descriptor, *, keep_failure):
    previous = registration(store, branch, descriptor)
    if previous is not None:
        return previous
    cut, _, result = current(store, state, 0)
    result.update(op=descriptor["op"], enacted=False)
    if keep_failure or result["status"] not in REPLAY_FAILURE:
        checkpoint(store, state, cut, result)
        store.new_branch(branch, state)
        store.event(branch, op=descriptor["op"], registration=descriptor, admission=result,
                    origin=state["origin"], parent=state["parent"])
    return result


def start(store, branch, req):
    fields(req, ["op", "branch", "program"], ["entry"])
    program = req["program"]
    program_words(program)
    entry = nat(req.get("entry", 0))
    state = state_of(program, entry, [], [], [], None, None)
    return initialize(store, branch, state, {"op": "capsule-start", "program": digest(program),
                                             "entry": entry}, keep_failure=False)


def archive_checkpoint(image, world):
    """Validate the source interpretation of each physical observation.

    Older snapshots retained both tapes without the admitting charts. A finite
    chart restricted to those observations records exactly what can be recovered.
    """
    logical, raw = image["prefix"], image.get("raw_prefix", image["prefix"])
    observation_words(logical)
    observation_words(raw)
    if len(raw) != len(logical):
        raise ValueError("physical evidence must cover the archived observations")
    stamp = image.get("checkpoint")
    if stamp is None:
        charts = []
        if raw != logical:
            names, fibers = {}, {}
            for (key, answer, bit), (physical, value, mark) in zip(logical, raw):
                if names.setdefault(key, physical) != physical:
                    raise ValueError("legacy capsule gives one key multiple physical origins")
                fibers.setdefault(key, set()).add((value, mark, answer, bit))
            charts = [{"names": [[k, v] for k, v in names.items()],
                       "read": [[k, [list(r) for r in rows]] for k, rows in fibers.items()]}]
        stamp = {"world": world, "version": None, "charts": charts, "basis": "observed-prefix"}
    fields(stamp, ["world", "version", "charts"], ["basis"])
    nat(stamp["world"])
    if stamp.get("basis") == "observed-prefix":
        if stamp["version"] is not None:
            raise ValueError("reconstructed charts have no historical cut version")
    elif "basis" in stamp or stamp["version"] is None:
        raise ValueError("invalid capsule checkpoint origin")
    else:
        nat(stamp["version"])
    charts = validate_charts(stamp["charts"])
    # Deduplicate repeated reads while preserving contradictory physical rows:
    # the chart codec rejects a single physical key with two different values.
    facts = [list(row) for row in dict.fromkeys(map(tuple, raw))]
    if raw_prefix({"facts": facts, "charts": charts}, logical) != raw:
        raise ValueError("archived charts do not recover their physical observations")
    return dict(stamp, charts=charts)


def seal(store, branch, state, root):
    rid = decimal_text(nat(root))
    old = store.one("SELECT content FROM roots WHERE id=?", rid)
    if old is not None:
        if old["kind"] == "capsule" and old["archive"]["branch"] == decimal_integer(branch):
            return old["archive"]
        raise ValueError("immutable root already has different contents")
    archive = {k: state[k] for k in ("program", "entry", "prefix", "evidence")}
    archive["raw_prefix"] = state.get("raw_prefix", state["prefix"])
    archive["checkpoint"] = archive_checkpoint(state, store.world)
    archive.update(world=store.world, branch=decimal_integer(branch), root=root)
    store.db.execute("INSERT INTO roots VALUES (?,?)", (rid, packed({"kind": "capsule", "archive": archive})))
    store.event(branch, op="seal-capsule", root=root, length=len(archive["prefix"]))
    return archive


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"], ["program"])
    a = fields(req["archive"], ["world", "branch", "root", "program", "entry", "prefix",
                                "evidence"], ["raw_prefix", "checkpoint"])
    origin = {k: nat(a[k]) for k in ("world", "branch", "root")}
    if origin["world"] == store.world:
        raise ValueError("capsule handoff requires another custodian")
    nat(a["entry"])
    program_words(a["program"])
    proposed = req.get("program", a["program"])
    program_words(proposed)
    raw = a.get("raw_prefix", a["prefix"])
    stamp = archive_checkpoint(a, origin["world"])
    address = decimal_text(origin["world"]), decimal_text(origin["root"])
    saved = store.one("SELECT archive FROM capsule_imports WHERE world=? AND root=?", *address)
    if saved is None:
        rows = set(map(tuple, raw))
        for offer in sequence(a["evidence"], "capsule evidence"):
            evidence.admit(store, offer)
            if tuple(offer["row"]) not in rows:
                raise ValueError("capsule offer concerns an unconsumed observation")
        store.db.execute("INSERT INTO capsule_imports VALUES (?,?,?)", (*address, packed(a)))
    elif saved != a:
        raise ValueError("custodian already registered another image at this source root")
    descriptor = {"op": "capsule-install", "origin": origin, "program": digest(proposed)}
    state = state_of(a["program"], a["entry"], a["prefix"], raw, a["evidence"], origin,
                     proposed if proposed != a["program"] else None)
    state["checkpoint"] = stamp
    return initialize(store, branch, state, descriptor, keep_failure=True)


def fork(store, branch, state, req):
    fields(req, ["op", "branch", "child"], ["program", "keep"])
    child = decimal_text(nat(req["child"]))
    descriptor = {"op": "capsule-fork", "parent": decimal_integer(branch)}
    if "program" in req:
        program_words(req["program"])
        descriptor["program"] = digest(req["program"])
    if "keep" in req:
        descriptor["keep"] = nat(req["keep"])
    previous = registration(store, child, descriptor)
    if previous is not None:
        return previous
    keep = req.get("keep", len(state["prefix"]))
    if keep > len(state["prefix"]):
        raise ValueError("retained prefix is longer than the archived computation")
    proposed = req.get("program", state["proposed"])
    raw = state.get("raw_prefix", state["prefix"])[:keep]
    rows = set(map(tuple, raw))
    offers = [o for o in state["evidence"] if tuple(o["row"]) in rows]
    copy = state_of(state["program"], state["entry"], state["prefix"][:keep], raw, offers,
                    state["origin"], proposed)
    seq, = store.db.execute("SELECT MAX(sequence) FROM journal WHERE branch=?", (branch,)).fetchone()
    copy["parent"] = {"branch": decimal_integer(branch), "sequence": seq, "keep": keep}
    return initialize(store, child, copy, descriptor, keep_failure=False)


def archive_digest(state):
    return digest([state["entry"], state["program"], state["prefix"]])


def cursor_key(state, cursor):
    if cursor["status"] == "parked":
        return cursor["key"]
    if cursor["status"] == "yield":
        # Budget zero exposes the PC of an available read. Decode it in the
        # layout used for this verdict; a prior layout can use another PC.
        _, revised, _ = compile_pair(*program_pair(state))
        return revised[cursor["pc"]]["ask"]["key"]
    return None


def issue(store, branch, state, result, pin, remaining):
    address = dict(pin, caller=store.world, branch=decimal_integer(branch),
                   archive=archive_digest(state))
    pending = state["pending"]
    if pending is None or any(pending["question"][k] != v for k, v in address.items()):
        slot = state["next_slot"]
        q = dict(address, slot=slot)
        state.update(pending={"question": q, "budget": remaining, "pc": result["pc"], "key": result["key"]},
                     next_slot=slot + 1)
        store.db.execute("INSERT INTO capsule_intents(branch,slot,question) VALUES (?,?,?)",
                         (branch, decimal_text(slot), packed(q)))
        store.event(branch, op="ask-capsule", question=q, cut_version=result["cut_version"])
    else:
        pending["budget"] = min(pending["budget"], remaining)
    return dict(result, op="ask-capsule", question=state["pending"]["question"])


def tick(store, branch, state, budget):
    if state["completed"] is not None:
        return dict(state["completed"], duplicate=True)
    cut, facts, result = current(store, state, budget)
    status = result["status"]
    result.update(op="capsule-" + status, enacted=False)
    if status in REPLAY_FAILURE:
        return result
    original = state["prefix"]
    checkpoint(store, state, cut, result)
    spent = len(state["prefix"]) - len(original)
    if spent:
        store.event(branch, op="capsule-progress", rows=state["prefix"][-spent:], cut_version=cut["version"])
    if status == "parked":
        key = physical_key(cut.get("charts", []), result["key"])
        pin = next((p for p in cut["pins"] if p["key"] == key), None)
        if any(row[0] == key for row in facts):
            result["hidden_key"] = key
        elif pin is not None and budget > spent:
            result = issue(store, branch, state, result, pin, budget - spent)
    if result["op"] != "ask-capsule":
        state["pending"] = None
    if status in ("wrote", "value"):
        if status == "wrote":
            effect = store.write(branch, result["grant"], 0, result["value"], [])
            if effect["op"] != "put":
                raise ValueError("capsule output object already exists")
            result.update(op="capsule-write", enacted=True, effect=effect)
        state["completed"] = result
        store.event(branch, **result)
    store.save(branch, state)
    return result


def deliver(store, branch, state, reply):
    fields(reply, ["question", "row"])
    q = reply["question"]
    if not isinstance(q, dict) or (q.get("caller"), q.get("branch")) != (store.world, decimal_integer(branch)):
        raise ValueError("capsule reply belongs to another branch")
    slot = decimal_text(nat(q["slot"]))
    intent = store.db.execute("SELECT question,reply,outcome FROM capsule_intents WHERE branch=? AND slot=?",
                              (branch, slot)).fetchone()
    if intent is None or intent[0] != packed(q):
        raise ValueError("capsule reply does not match an issued question")
    encoded = packed(reply)
    if intent[1] is not None:
        if intent[1] != encoded:
            raise ValueError("capsule slot settled with another reply")
        return dict(json_words.loads(intent[2]), duplicate=True)
    pending = state["pending"]
    cut, _, cursor = current(store, state, 0)
    active = pending is not None and pending["question"] == q
    same_pin = any(all(p[k] == q[k] for k in ("world", "root", "key")) for p in cut["pins"])
    # A chart change can move this logical read while the retired physical pin
    # remains live for an unrelated read. Its reply cannot drive that future.
    same_archive = active and q["archive"] == archive_digest(state)
    same_read = (same_archive and same_pin and cursor_key(state, cursor) == pending["key"]
                 and physical_key(cut.get("charts", []), pending["key"]) == q["key"])
    evidence.admit(store, reply)
    if active:
        state["pending"] = None
        store.save(branch, state)
    if same_read:
        result = tick(store, branch, state, pending["budget"])
    elif same_archive and same_pin and cursor["status"] in REPLAY_FAILURE:
        result = dict(cursor, op="capsule-" + cursor["status"], enacted=False)
    else:
        result = {"op": "capsule-displaced", "status": "displaced", "duplicate": False,
                  "cut_version": cut["version"], "enacted": False}
    store.db.execute("UPDATE capsule_intents SET reply=?,outcome=? WHERE branch=? AND slot=?",
                     (encoded, packed(result), branch, slot))
    store.event(branch, op="receive-capsule", slot=q["slot"], status=result["status"],
                cut_version=cut["version"])
    return result


def handle(store, branch, state, req):
    op = req["op"]
    if op == "output":
        return state["completed"]
    if op == "capsule-origin":
        address = state["origin"]
        if address is None:
            return None
        return store.one("SELECT archive FROM capsule_imports WHERE world=? AND root=?",
                         decimal_text(address["world"]), decimal_text(address["root"]))
    if op == "seal-capsule":
        return seal(store, branch, state, req["root"])
    if op == "fork":
        return fork(store, branch, state, req)
    if op == "deliver-capsule":
        return deliver(store, branch, state, req["reply"])
    if op in ("tick", "capsule-question"):
        budget = nat(req.get("budget", 1))
        result = tick(store, branch, state, budget)
        if op == "capsule-question" and result["op"] != "ask-capsule":
            raise ValueError("resident is not issuing a capsule question")
        return result
    raise ValueError("unknown capsule resident operation")
