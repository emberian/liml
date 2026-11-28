"""Portable, occurrence-indexed origins of settled Candle ground judgments.

A trusted scoped seal records issuance. A recipient rechecks the addressed
source and ancestry here; Candle replays the selected derivations at composition.
"""
from candle import common, transport
from calculus.notation import fields, nat, sequence

from . import json_words, scoped_ground, scoped_lineage
from .capsule_store import digest, packed
from .language import decimal_integer, decimal_text
from .vat import Refused


SCHEMA = """
CREATE TABLE IF NOT EXISTS scoped_ground_rules (
    branch TEXT NOT NULL, rule_digest TEXT NOT NULL, rule TEXT NOT NULL,
    PRIMARY KEY (branch,rule_digest)
);
"""


def remember_rule(store, branch, rule):
    store.db.execute("INSERT OR IGNORE INTO scoped_ground_rules VALUES (?,?,?)",
                     (branch, digest(rule), packed(rule)))


def _pin(obj):
    return {k: nat(obj[k]) for k in ("world", "branch", "root")}


def _address(value):
    if value is not None:
        fields(value, ["world", "branch", "root"])
        _pin(value)


def _publication(store, pin):
    if pin is None:
        return None
    root = decimal_text(pin["root"])
    if pin["world"] == store.world:
        obj = store.one("SELECT content FROM roots WHERE id=?", root)
        if obj is None or obj.get("kind") != "scoped":
            raise Refused("unknown local scoped source publication")
        archive = obj["archive"]
    else:
        archive = store.one("SELECT archive FROM scoped_imports WHERE world=? AND root=?",
                            decimal_text(pin["world"]), root)
    if archive is not None and _pin(archive) != pin:
        raise Refused("scoped source pin names a different branch")
    return archive


def _hop(archive):
    return dict(_pin(archive), parent=archive["parent"], revision=archive["revision"],
                image=digest(archive["image"]))


def _extends(image, archive, lineage):
    revision = archive["revision"]
    prefix = dict(image, turns=image["turns"][:revision])
    return (revision <= len(image["turns"]) and packed(archive["image"]) == packed(prefix)
            and packed(archive.get("lineage", [])) == packed(lineage))


def _prefix(image, revision):
    if not 0 < nat(revision) <= len(image["turns"]):
        raise Refused("ground source revision lies outside the sealed journal")
    return dict(image, turns=image["turns"][:revision])


def _occurrence(image, fact):
    turn = image["turns"][-1]
    if turn["status"] != "family-wait":
        raise Refused("ground source revision was not a parked family return")
    event = turn["event"]
    labels = [label for label, *row in event["claims"] if row == fact]
    if not labels:
        raise Refused("ground source was not requested by its archived return")
    return labels, (event["invocation"], event["row"], event["journal"])


def _rule(store, branch, state, claim):
    scope = claim["scope"]
    key = "".join(f"{word:016x}" for word in scope[14:])
    recorded = store.one("SELECT rule FROM scoped_ground_rules WHERE branch=? AND rule_digest=?",
                         branch, key)
    if recorded is not None:
        return recorded
    # Legacy questions predate the rule snapshot. Recover only an exact
    # preimage, including the cases omitted by the original projection.
    candidates = list(state["live_policy"].get("proof_rules", []))
    candidates.append({"ground": scope[7:9], "provider": {"world": scope[5], "root": scope[6]},
                       "cases": claim["cases"]})
    for command, in store.db.execute("SELECT command FROM scoped_transitions WHERE branch=?", (branch,)):
        command = json_words.loads(command)
        if command["op"] == "set-scoped-authority":
            candidates.extend(command["live_policy"].get("proof_rules", []))
    return next((r for r in candidates if digest(r) == key), None)


def _records(store, branch):
    for q, reply, result in store.db.execute(
            "SELECT question,reply,result FROM scoped_ground_offers WHERE branch=? AND "
            "reply IS NOT NULL AND result IS NOT NULL ORDER BY slot", (branch,)):
        q, reply, result = map(json_words.loads, (q, reply, result))
        if q["claim"]["scope"][:2] != [54, 1] or result["status"] != "ground-admitted":
            continue
        if packed(reply["question"]) != packed(q) or reply["witness"] != q["candidate"]:
            raise Refused("ground origin disagrees with its settled question")
        yield q, result, reply["proof"]
    for job, result in store.db.execute(
            "SELECT t.job,o.result FROM scoped_ground_transports t JOIN scoped_ground_offers o "
            "ON o.branch=t.branch AND o.slot=t.slot WHERE t.branch=? AND o.result IS NOT NULL ORDER BY t.slot",
            (branch,)):
        job, result = json_words.loads(job), json_words.loads(result)
        if result.get("proof") is not None:
            yield job["target"], result, result["proof"]


def _check_source(item, image, lineage):
    ticket = item["ticket"]
    fields(ticket, ["format", "world", "branch", "revision", "epoch", "origin", "authority", "image"],
           ["lineage", "ground_payments"])
    if ticket["format"] != "scoped-ticket/1":
        raise Refused("unknown ground source ticket")
    for key in ("world", "branch", "revision", "epoch"):
        nat(ticket[key])
    for key in ("image", "authority", "ground_payments"):
        if key in ticket:
            scoped_lineage._hash(ticket[key])
    _address(ticket["origin"])
    if ("lineage" in ticket) != bool(lineage) or (lineage and ticket["lineage"] != digest(lineage)):
        raise Refused("ground source ticket names a different edit lineage")
    if lineage and ticket["revision"] < lineage[-1]["ticket"]["revision"]:
        raise Refused("ground source predates the last client edit")
    before = _prefix(image, ticket["revision"])
    if digest(before) != ticket["image"]:
        raise Refused("ground source differs from its historical image")
    fact = sequence(item["fact"], "ground", 3)
    for n in fact:
        nat(n)
    donor = fields(item["donor"], ["world", "root"])
    rule = item["rule"]
    scoped_ground.validate_rules([rule])
    claim = fields(item["claim"], ["scope", "cases"])
    common.validate_claim(**claim)
    labels, occurrence = _occurrence(before, fact)
    table = dict(rule["cases"])
    if (rule["ground"] != fact[:2] or packed(rule["provider"]) != packed(donor)
            or donor["world"] == ticket["world"] or any(label not in table for label in labels)
            or claim["cases"] != [[label, table[label]] for label in labels]):
        raise Refused("historical ground cases or donor do not match the parked occurrence")
    scope = [54, 1, ticket["world"], ticket["branch"], ticket["epoch"], donor["world"], donor["root"],
             *fact, *scoped_ground._digest_words([ticket["origin"], lineage, before]),
             *scoped_ground._digest_words(rule)]
    if claim["scope"] != scope:
        raise Refused("ground origin claim does not match its history and rule")
    proof = item["proof"]
    nodes = transport._source_nodes(claim, fact[2], proof)
    if proof.get("profile") == common.PROFILE:
        picks = sequence(nodes[0]["picks"], "ground proof membership steps", len(labels))
        for (_, options), pick in zip(claim["cases"], picks):
            if nat(pick) >= len(options) or options[pick] != fact[2]:
                raise Refused("ground proof selects another witness")
    return occurrence


def _local(store, branch, state, root):
    for q, result, proof in _records(store, branch):
        claim = q["claim"]
        fact = claim["scope"][7:10]
        if (packed(result["claim"]) != packed(claim) or result["fact"] != fact or q["candidate"] != fact[2]
                or result["event_sha256"] != proof["event_sha256"]):
            raise Refused("settled ground result differs from its addressed proof")
        ticket = result["ticket"]
        if (ticket["world"] != store.world or ticket["branch"] != decimal_integer(branch)
                or [q["caller"], q["branch"]] != [ticket["world"], ticket["branch"]]
                or ticket["origin"] != state["origin"]):
            raise Refused("settled ground came from another branch")
        rule = _rule(store, branch, state, claim)
        if rule is None:
            continue
        source = {"world": store.world, "branch": decimal_integer(branch), "root": root}
        yield {"source": source, "ticket": ticket, "fact": fact, "rule": rule,
               "donor": {"world": q["world"], "root": q["root"]}, "claim": claim, "proof": proof, "route": []}


def _inherited(store, state):
    if state["origin"] is None:
        return []
    archive = _publication(store, state["origin"])
    if archive is None:
        raise Refused("the origin of the scoped branch has no imported seal")
    if not _extends(state["image"], archive, state.get("lineage", [])):
        raise Refused("ground receipt lost its sealed source history")
    return archive.get("ground_origins", [])


def _at_publication(item, archive, store):
    fields(item, ["source", "ticket", "fact", "donor", "rule", "claim", "proof", "route"])
    _address(item["source"])
    route = sequence(item["route"], "ground source custody route")
    if not route or item["source"] != _pin(route[0]) or packed(route[-1]) != packed(_hop(archive)):
        raise Refused("ground receipt is not bound to this publication")
    ticket = item["ticket"]
    _check_source(item, archive["image"], archive.get("lineage", []))
    parent, revision = ticket["origin"], ticket["revision"]
    if (ticket["world"], ticket["branch"]) != (item["source"]["world"], item["source"]["branch"]):
        raise Refused("ground origin and its ticket name different owners")
    if parent is not None and store is not None:
        birth = _publication(store, parent)
        if birth is not None and (birth["revision"] > revision or
                                  not _extends(archive["image"], birth, archive.get("lineage", []))):
            raise Refused("ground predates or changes its source branch's imported history")
    seen = set()
    for index, hop in enumerate(route):
        fields(hop, ["world", "branch", "root", "parent", "image", "revision"])
        pin = _pin(hop)
        _address(hop["parent"])
        key = pin["world"], pin["root"]
        if (hop["parent"] != parent or key in seen or (parent is not None and pin["world"] == parent["world"])
                or not revision <= nat(hop["revision"]) <= archive["revision"]
                or hop["image"] != digest(_prefix(archive["image"], hop["revision"]))):
            raise Refused("ground custody route disagrees with the captured journal")
        if store is not None and index < len(route) - 1:
            previous = _publication(store, pin)
            if previous is not None:
                saved = dict(item, route=route[:index + 1])
                if not any(packed(row) == packed(saved) for row in previous.get("ground_origins", [])):
                    raise Refused("known scoped publication does not contain the claimed receipt")
        seen.add(key)
        parent, revision = pin, hop["revision"]


def validate(archive, store=None):
    origins = sequence(archive.get("ground_origins", []), "sealed ground origins")
    seen = set()
    for item in origins:
        _at_publication(item, archive, store)
        key = digest(item["claim"])
        if key in seen:
            raise Refused("duplicate ground origin in scoped seal")
        seen.add(key)


def _unique(items):
    seen = set()
    for item in items:
        key = digest(item["claim"])
        if key not in seen:
            seen.add(key)
            yield item


def export(store, branch, state, root):
    head = {"world": store.world, "branch": decimal_integer(branch), "root": nat(root),
            "parent": state["origin"], "revision": len(state["image"]["turns"]), "image": digest(state["image"])}
    receipts = _unique([*_inherited(store, state), *_local(store, branch, state, root)])
    result = []
    for item in receipts:
        _check_source(item, state["image"], state.get("lineage", []))
        result.append(dict(item, route=[*item["route"], head]))
    return result


def eligible(store, branch, state, fact, donor):
    image = state["image"]
    if not image["turns"] or image["turns"][-1]["status"] != "family-wait":
        return []
    _, target = _occurrence(image, fact)
    out = []
    for item in _unique([*_inherited(store, state), *_local(store, branch, state, None)]):
        if item["fact"] != fact or packed(item["donor"]) != packed(donor):
            continue
        occurrence = _check_source(item, image, state.get("lineage", []))
        revision = item["ticket"]["revision"]
        if (packed(occurrence) == packed(target) and
                all(t["status"] == "family-wait" for t in image["turns"][revision:])):
            out.append(item)
    return out
