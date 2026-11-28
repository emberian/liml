"""Discharge a parked conversion fact under a receiver-owned, branch-local rule."""
from candle import common
from calculus.check import check
from calculus.conversion import conversion_packet
from calculus.notation import fields, nat
from . import foliation, growing_requests as growth
from .capsule_store import digest
from .language import decimal_integer


def configure(store, branch, state, request):
    fields(request, ["op", "branch", "root", "key", "provider", "cases"])
    root, key = nat(request["root"]), nat(request["key"])
    provider = fields(request["provider"], ["world", "root"])
    world, pin = nat(provider["world"]), nat(provider["root"])
    if world == store.world:
        raise ValueError("a conversion proof donor belongs to another vat")
    cases = request["cases"]
    common.validate_claim([store.world, decimal_integer(branch), root, key, world, pin], cases)
    rules = state.setdefault("fact_rules", [])
    old = rule_for(state, root, key)
    body = dict(root=root, key=key, provider={"world": world, "root": pin}, cases=cases)
    if old and all(old[k] == v for k, v in body.items()):
        return old
    rule = dict(body, version=old["version"] + 1 if old else 1)
    if old:
        rules[rules.index(old)] = rule
    else:
        rules.append(rule)
    store.save(branch, state)
    store.event(branch, op="conversion-proof-rule", rule=rule)
    return rule


def rule_for(state, root, key):
    return next((r for r in state.get("fact_rules", []) if (r["root"], r["key"]) == (root, key)), None)


def binding(state):
    from .conversion_store import judgment
    request = judgment(state, [])
    packet = conversion_packet(request)
    phase = {"resume-conversion": 1, "issue-conversion": 2, "return-conversion": 3}[request["op"]]
    h = digest(packet)
    return packet, phase, [int(h[i:i + 8], 16) for i in range(0, len(h), 8)]


def question(world, branch, slot, cut, rule, fact, phase, packet_hash):
    donor = rule["provider"]
    scope = [28, 29, world, decimal_integer(branch), slot, cut["version"], rule["version"],
             donor["world"], donor["root"], *fact, phase, *packet_hash]
    return dict(caller=world, branch=decimal_integer(branch), slot=slot, **donor,
                candidate=fact[2], claim=dict(scope=scope, cases=rule["cases"]))


def matches(store, branch, state, cut, binding_, item):
    packet, phase, packet_hash = binding_
    fact, q = item["fact"], item["question"]
    rule = rule_for(state, *fact[:2])
    return (rule is not None and packet == item["packet"] and
            question(store.world, branch, q["slot"], cut, rule, fact, phase, packet_hash) == q)


def effective(store, branch, state, cut):
    """Overlay only proven hypotheses at this exact phase for this branch."""
    items = state.get("fact_offers", [])
    if not items:
        return cut["facts"], []
    binding_ = binding(state)
    live = [item for item in items if item.get("receipt", {}).get("status") == "admitted"
            and matches(store, branch, state, cut, binding_, item)]
    return cut["facts"] + [item["fact"] for item in live], [item["receipt"] for item in live]


def outstanding(store, branch, state, cut, missing):
    if not state.get("fact_rules"):
        return None
    packet, phase, packet_hash = binding_ = binding(state)
    for fact in missing:
        rule = rule_for(state, *fact[:2])
        if not rule or not rule["cases"] or not all(fact[2] in options for _, options in rule["cases"]):
            continue
        items = state.setdefault("fact_offers", [])
        previous = next((x for x in items if x["fact"] == fact and
                         matches(store, branch, state, cut, binding_, x)), None)
        if previous:
            if "receipt" not in previous:
                return previous["question"]
            continue
        slot = state["next_slot"]
        q = question(store.world, branch, slot, cut, rule, fact, phase, packet_hash)
        common.validate_claim(q["claim"]["scope"], q["claim"]["cases"])
        state["next_slot"] += 1
        items.append(dict(question=q, packet=packet, fact=fact))
        store.save(branch, state)
        store.event(branch, op="ask-fact", fact=fact, question=q)
        return q
    return None


def addressed(store, branch, state, reply):
    fields(reply, ["question", "witness", "proof"])
    q = reply["question"]
    if not isinstance(q, dict) or (q.get("caller"), q.get("branch")) != (store.world, decimal_integer(branch)):
        raise ValueError("proof reply has a different recipient")
    item = next((x for x in state.get("fact_offers", []) if x["question"] == q), None)
    if item is None:
        raise ValueError("proof reply does not name an issued fact request")
    if "receipt" in item and item["reply"] != reply:
        raise ValueError("a different proof reply already settled this slot")
    return item


def still_missing(store, branch, state, item):
    from .conversion_store import judgment
    if state["completed"] is not None:
        return False
    cut = growth.current_cut(store)
    if not matches(store, branch, state, cut, binding(state), item):
        return False
    facts, _ = effective(store, branch, state, cut)
    result = check(judgment(state, facts), kernel=store.kernel)
    return result["status"] == "missing-facts" and item["fact"] in result["missing_facts"]


def receive(store, branch, reply):
    """Run Candle outside the writer transaction. Recheck the exact call under lock."""
    with store.transaction(read=True):
        state = store.state(branch)
        item = addressed(store, branch, state, reply)
        if "receipt" in item:
            return dict(item["receipt"], duplicate=True)
        live = still_missing(store, branch, state, item)
    event = None
    q, value = reply["question"], reply["witness"]
    if live and value is not None:
        if type(value) is not int or value != q["candidate"]:
            raise ValueError("proof names a different ground witness")
        claim = q["claim"]
        event = common.verify(claim["scope"], claim["cases"], value, reply["proof"])
    elif live and reply["proof"] is not None:
        raise ValueError("an unavailable witness cannot carry a proof")
    with store.transaction():
        state = store.state(branch)
        item = addressed(store, branch, state, reply)
        if "receipt" in item:
            return dict(item["receipt"], duplicate=True)
        if not still_missing(store, branch, state, item):
            status = "stale"
        elif value is None:
            status = "unavailable"
        else:
            claim = q["claim"]
            if event is None or foliation.common_witness(store.kernel, value, claim["scope"],
                                                         claim["scope"], claim["cases"]) != 0:
                raise ValueError("current receiving cases do not support the checked proof")
            status = "admitted"
        receipt = dict(op="conversion-proof", status=status, fact=item["fact"], slot=q["slot"],
                       event_sha256=event, cut_version=growth.current_cut(store)["version"], duplicate=False)
        if status == "admitted":
            proof = reply["proof"]
            receipt["proof_profile"] = proof["profile"]
            receipt["source_events"] = [node["event_sha256"] for node in proof.get("nodes", [])[:-1]]
        item.update(reply=reply, receipt=receipt)
        store.save(branch, state)
        store.event(branch, **receipt)
        return receipt


def publish(store, request):
    """Seal admitted theorem receipts as reusable premises for another receiver."""
    from candle.transport import MAX_NODES
    from .capsule_store import packed
    from .language import decimal_text
    fields(request, ["op", "root", "sources"])
    root = decimal_text(nat(request["root"]))
    refs = request["sources"]
    if not isinstance(refs, list) or not 0 < len(refs) < MAX_NODES:
        raise ValueError("a conversion proof publication needs a bounded list of prior receipts")
    sources, fact = [], None
    for ref in refs:
        if not isinstance(ref, list) or len(ref) != 2:
            raise ValueError("a source receipt is addressed by its local branch and slot")
        branch, slot = (nat(x) for x in ref)
        state = store.state(decimal_text(branch))
        item = next((x for x in state.get("fact_offers", []) if x["question"]["slot"] == slot), None)
        if item is None or item.get("receipt", {}).get("status") != "admitted":
            raise ValueError("publication requires a locally admitted conversion proof")
        if fact is not None and item["fact"] != fact:
            raise ValueError("published proof premises must establish the same ground triple")
        fact = item["fact"]
        sources.append(dict(claim=item["question"]["claim"], proof=item["reply"]["proof"]))
    content = dict(kind="conversion-proofs", fact=fact, sources=sources, addresses=refs)
    known = store.one("SELECT content FROM roots WHERE id=?", root)
    if known is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, packed(content)))
    elif known != content:
        raise ValueError("immutable root already has different contents")
    return dict(fact=fact, events=[source["proof"]["event_sha256"] for source in sources])


def derive(content, question):
    """Reindex the recorded theorem graph on the target's own accepted cases."""
    from candle.transport import compose
    claim, fact = question["claim"], content["fact"]
    scope = claim["scope"]
    if (len(scope) != 21 or scope[:2] != [28, 29] or scope[9:12] != fact
            or question.get("candidate") != fact[2] or not claim["cases"]):
        return None, None
    sources, picks = [], []
    for row in claim["cases"]:
        source = next((s for s in content["sources"] if row in s["claim"]["cases"]), None)
        if source is None:
            return None, None
        if source not in sources:
            sources.append(source)
        picks.append(sources.index(source))
    return fact[2], compose(claim, fact[2], sources, source_for_case=picks)
