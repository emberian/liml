"""Address a Candle membership proof to one missing ground of a parked scoped call."""
from candle import common, transport
from calculus.notation import fields, nat
from . import json_words, scoped_checkpoint, scoped_ground_candle, scoped_ground_origins, scoped_store
from .capsule_store import digest, packed
from .language import decimal_integer, decimal_text
from .vat import Refused


SCHEMA = """
CREATE TABLE IF NOT EXISTS scoped_ground_offers (
    branch TEXT NOT NULL, slot INTEGER NOT NULL, subject TEXT NOT NULL,
    question TEXT NOT NULL, reply TEXT, result TEXT,
    PRIMARY KEY(branch,slot), UNIQUE(branch,subject)
);
"""


def validate_rules(rules):
    if not isinstance(rules, list):
        raise Refused("ground proof rules must be a list")
    addresses = set()
    for rule in rules:
        fields(rule, ["ground", "provider", "cases"], ["row_maps", "strategy"])
        ground = rule["ground"]
        if not isinstance(ground, list) or len(ground) != 2:
            raise Refused("proof rule needs a ground root and key")
        addr = tuple(map(nat, ground))
        if addr in addresses:
            raise Refused("more than one proof rule for a ground address")
        addresses.add(addr)
        provider = fields(rule["provider"], ["world", "root"])
        common.validate_claim([*addr, nat(provider["world"]), nat(provider["root"])], rule["cases"])
        if "strategy" in rule:
            from .scoped_strategy_program import validate
            validate(rule["strategy"])
        if "row_maps" in rule:
            scoped_ground_candle.validate_maps(rule["row_maps"], rule["cases"])


def _digest_words(value):
    raw = bytes.fromhex(digest(value))
    return [int.from_bytes(raw[i:i + 8], "big") for i in range(0, len(raw), 8)]


def deposit(state, fact):
    """Finance this parked attempt. A new cut must adjudicate its own case rows."""
    state["ground_payments"] = sorted([*state.get("ground_payments", []), fact])


def direct_certificate(proof):
    if not isinstance(proof, dict) or proof.get("profile") not in (common.PROFILE, transport.PROFILE):
        raise Refused("a structurally mapped proof requires its receiving transport rule")


def rule_for(policy, address):
    return next((r for r in policy.get("proof_rules", []) if r["ground"] == address), None)


def _subject(store, branch, state, fact, *, remember=False):
    if state.get("kind") != "scoped" or not isinstance(fact, list) or len(fact) != 3:
        raise Refused("expected a scoped call and a ground triple")
    root, key, value = map(nat, fact)
    turns = state["image"]["turns"]
    if not turns or turns[-1]["status"] != "family-wait":
        raise Refused("no parked family return at this cut")
    live = state["live_policy"]
    if fact in live.get("grounds", []) or fact in state.get("ground_payments", []):
        raise Refused("the receiving cut already supplies this ground")
    labels = [label for label, *row in turns[-1]["event"]["claims"] if row == fact]
    if not labels:
        raise Refused("the parked return did not demand this ground")
    rule = rule_for(live, [root, key])
    if rule is None or rule["provider"]["world"] == store.world:
        raise Refused("no remote proof donor admitted for this ground")
    table = dict(rule["cases"])
    if any(label not in table for label in labels):
        raise Refused("the receiving proof rule does not cover every use of the ground")
    cases = [[label, table[label]] for label in labels]
    provider = rule["provider"]
    owner = decimal_integer(branch)
    # The image digest binds logical route, original binding, selected edition,
    # complete reached journal and pending call. The authority epoch changes on
    # an owner edit. Independent fact deposits at this image commute.
    scope = [54, 1, store.world, owner, state["epoch"], provider["world"], provider["root"],
             *fact, *_digest_words([state["origin"], state.get("lineage", []), state["image"]]), *_digest_words(rule)]
    common.validate_claim(scope, cases)
    if remember:
        scoped_ground_origins.remember_rule(store, branch, rule)
    return {"caller": store.world, "branch": owner, "world": provider["world"],
            "root": provider["root"], "candidate": value, "claim": {"scope": scope, "cases": cases}}


def issued_subject(store, branch, state, ticket, fact):
    if state.get("kind") != "scoped" or packed(scoped_store.ticket(store, branch, state)) != packed(ticket):
        raise Refused("stale or foreign scoped ground ticket")
    return _subject(store, branch, state, fact, remember=True)


def reserve(store, branch, body):
    """Direct and residual offers share the donor's (owner, branch, slot) address space."""
    subject = packed(body)
    prior = store.one("SELECT question FROM scoped_ground_offers WHERE branch=? AND subject=?", branch, subject)
    if prior is not None:
        return prior, False
    slot, = store.db.execute("SELECT COALESCE(MAX(slot)+1,0) FROM scoped_ground_offers WHERE branch=?",
                             (branch,)).fetchone()
    q = dict(body, slot=slot)
    store.db.execute("INSERT INTO scoped_ground_offers(branch,slot,subject,question) VALUES (?,?,?,?)",
                     (branch, slot, subject, packed(q)))
    return q, True


def _direct_rule(state, address):
    rule = rule_for(state["live_policy"], address)
    if rule is not None and "strategy" in rule:
        raise Refused("the receiving rule requires its mounted support strategy")


def question(store, req):
    fields(req, ["op", "branch", "ticket", "fact"])
    branch = decimal_text(nat(req["branch"]))
    state = store.state(branch)
    body = issued_subject(store, branch, state, req["ticket"], req["fact"])
    _direct_rule(state, req["fact"][:2])
    q, fresh = reserve(store, branch, body)
    if fresh:
        store.event(branch, op=req["op"], ground=req["fact"], question=q)
    return q


def _current(store, branch, reply):
    q = fields(reply["question"], ["caller", "branch", "slot", "world", "root", "candidate", "claim"])
    if nat(q["caller"]) != store.world or decimal_text(nat(q["branch"])) != branch:
        raise Refused("scoped proof addresses another receiving vat or branch")
    saved = store.db.execute("SELECT question,reply,result FROM scoped_ground_offers WHERE branch=? AND slot=?",
                             (branch, nat(q["slot"]))).fetchone()
    if saved is None or packed(q) != saved[0]:
        raise Refused("scoped proof does not match the issued question")
    state = store.state(branch)
    scope = q["claim"]["scope"]
    if state["epoch"] != scope[4]:
        raise Refused("the receiving authority changed after the proof was requested")
    _direct_rule(state, scope[7:9])
    if saved[1] is not None:
        if saved[1] != packed(reply):
            raise Refused("another certificate already settled this request")
        return state, dict(json_words.loads(saved[2]), duplicate=True)
    body = _subject(store, branch, state, scope[7:10])
    if packed(dict(body, slot=q["slot"])) != packed(q):
        raise Refused("the parked return or its receiving rule has changed")
    return state, None


def check_return_authority(store, state, *, branch=None):
    """Recheck the parked return under current grants without spending its policy state."""
    traces = scoped_store.warrant_book(store, branch, state)[0] if branch is not None else ()
    scoped_checkpoint.advance_turn(store.kernel, state["image"], state["replay_policy"], state["live_policy"],
                                   cut_grounds=state.get("ground_payments", []), trace_book=traces)


def receive(store, req):
    fields(req, ["op", "branch", "reply"])
    branch = decimal_text(nat(req["branch"]))
    reply = fields(req["reply"], ["question", "witness", "proof"])
    with store.transaction(read=True):
        state, result = _current(store, branch, reply)
        if result is not None:
            return result
    check_return_authority(store, state, branch=branch)
    q = reply["question"]
    witness, proof = reply["witness"], reply["proof"]
    if witness is None:
        if proof is not None:
            raise Refused("a negative donor reply cannot carry a proof")
        event = None
    else:
        if nat(witness) != q["candidate"]:
            raise Refused("the witness differs from the dependent reply value")
        direct_certificate(proof)
        event = common.verify(**q["claim"], witness=witness, certificate=proof)
    with store.transaction():
        state, previous = _current(store, branch, reply)
        if previous is not None:
            return previous
        fact = q["claim"]["scope"][7:10]
        if event is not None:
            deposit(state, fact)
            store.save(branch, state)
        result = {"status": "ground-admitted" if event is not None else "ground-unavailable", "fact": fact,
                  "claim": q["claim"], "event_sha256": event, "duplicate": False,
                  "ticket": scoped_store.ticket(store, branch, state)}
        store.db.execute("UPDATE scoped_ground_offers SET reply=?,result=? WHERE branch=? AND slot=?",
                         (packed(reply), packed(result), branch, q["slot"]))
        store.event(branch, op=req["op"], question=q, certificate=proof, result=result)
        return result
