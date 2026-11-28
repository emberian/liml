"""Publish the receiver's explanation for a proposed reindexing of one proof case."""
from candle import common, obstruction, rowmap
from calculus.notation import fields, nat
from . import scoped_ground, scoped_ground_origins, scoped_store
from .capsule_store import digest, packed
from .language import decimal_text
from .vat import Refused


def classify(old, current, declared):
    """Exhibit the declared map, its canonical repair, or a separating old position."""
    positions = {}
    for index, value in enumerate(current):
        positions.setdefault(value, index)
    for index, value in enumerate(old):
        if value not in positions:
            return {"status": "no-total-map", "source_position": index, "alternative": value}
    canonical = [positions[value] for value in old]
    try:
        rowmap.positions(old, current, declared)
    except ValueError:
        return {"status": "repairable-map", "positions": canonical}
    return {"status": "admissible-map", "positions": declared}


def _scope(item):
    declaration = item["declaration"]
    raw = bytes.fromhex(declaration["origin"])
    origin = [int.from_bytes(raw[i:i + 8], "big") for i in range(0, len(raw), 8)]
    return [54, 3, *item["claim"]["scope"], item["issuer"]["world"], item["issuer"]["root"],
            *scoped_ground._digest_words(item["ticket"]), *scoped_ground._digest_words(declaration),
            *origin, declaration["source"], declaration["target"]]


def verify_obstruction(item):
    """Replay the mathematical refutation against this audit's stated finite menus."""
    if item["kind"] != "scoped-map-audit" or item["status"] != "no-total-map":
        raise Refused("this audit has no finite obstruction proof")
    declaration = item["declaration"]
    claim = fields(item["claim"], ["scope", "cases"])
    scope = claim["scope"]
    common.validate_claim(scope, claim["cases"])
    fields(declaration, ["origin", "source", "target", "positions"])
    target = dict(claim["cases"]).get(declaration["target"])
    ticket = item["ticket"]
    if (len(scope) != 18 or scope[:2] != [54, 1] or item["fact"] != scope[7:10]
            or scope[2:5] != [ticket["world"], ticket["branch"], ticket["epoch"]]
            or item["issuer"]["world"] != ticket["world"] or target is None
            or item["witness_listed"] is not (scope[9] in target)):
        raise Refused("audit metadata disagrees with the scoped Ground or receiving case")
    old = item["source_options"]
    expected = classify(old, target, declaration["positions"])
    if (expected["status"] != "no-total-map" or item["alternative"] != expected["alternative"]
            or item["source_position"] != expected["source_position"]
            or item["certificate"]["source_position"] != expected["source_position"]):
        raise Refused("the reported counterexample disagrees with these case menus")
    return obstruction.verify(_scope(item), old, target, item["certificate"])


def _audit(store, branch, state, req):
    fact, label = req["fact"], nat(req["label"])
    target = scoped_ground._subject(store, branch, state, fact)
    rule = scoped_ground.rule_for(state["live_policy"], fact[:2])
    decl = next((m for m in rule.get("row_maps", []) if m["target"] == label), None)
    current = dict(target["claim"]["cases"]).get(label)
    if decl is None or current is None:
        raise Refused("case has no active receiver-authored row map")
    item = {"kind": "scoped-map-audit", "issuer": {"world": store.world, "root": req["root"]},
            "ticket": req["ticket"], "fact": fact, "claim": target["claim"], "declaration": decl,
            "witness_listed": fact[2] in current}
    provider = rule["provider"]
    available = scoped_ground_origins.eligible(store, branch, state, fact, provider)
    source = next((s for s in available if s["proof"]["event_sha256"] == decl["origin"]), None)
    if source is None:
        return dict(item, status="origin-unavailable")
    prior = dict(source["claim"]["cases"]).get(decl["source"])
    if prior is None:
        return dict(item, status="source-case-unavailable")
    return dict(item, source_options=prior, **classify(prior, current, decl["positions"]))


def publish(store, req):
    fields(req, ["op", "branch", "ticket", "root", "fact", "label"])
    branch, root = decimal_text(nat(req["branch"])), decimal_text(nat(req["root"]))
    registration = digest(req)

    def recorded():
        prior = store.one("SELECT content FROM roots WHERE id=?", root)
        if prior is not None and (prior.get("kind") != "scoped-map-audit" or
                                  prior.get("registration") != registration):
            raise Refused("immutable audit root already has a different publication")
        return prior

    def current():
        state = store.state(branch)
        if state.get("kind") != "scoped" or packed(scoped_store.ticket(store, branch, state)) != packed(req["ticket"]):
            raise Refused("stale or foreign scoped map audit")
        return state

    with store.transaction(read=True):
        old = recorded()
        if old is not None:
            return old
        state = current()
        item = _audit(store, branch, state, req)
    scoped_ground.check_return_authority(store, state, branch=branch)
    if item["status"] == "no-total-map":
        destination = dict(item["claim"]["cases"])[req["label"]]
        item["certificate"] = obstruction.prove(_scope(item), item["source_options"], destination,
                                                item["source_position"])
    item["registration"] = registration
    with store.transaction():
        old = recorded()
        if old is not None:
            return old
        current()
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, packed(item)))
        store.event(branch, op=req["op"], root=req["root"], registration=registration, status=item["status"])
    return item
