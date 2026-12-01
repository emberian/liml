"""Portable, occurrence-indexed origins of settled Candle ground judgments.

A trusted scoped seal records issuance. A recipient rechecks the addressed
source and ancestry here; Candle replays the selected derivations at composition.
"""
from candle import common, rowmap, transport
from calculus.notation import fields, nat, sequence

from . import json_words, scoped_ground, scoped_ground_candle, scoped_lineage
from .capsule_store import digest, packed
from .language import decimal_integer, decimal_text
from .vat import Refused


EDGE_FORMAT = "scoped-ground-edges/1"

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
        scoped_ground.direct_certificate(reply["proof"])
        yield q, result, reply["proof"], None
    for job, result, reply in store.db.execute(
            "SELECT t.job,o.result,o.reply FROM scoped_ground_transports t JOIN scoped_ground_offers o "
            "ON o.branch=t.branch AND o.slot=t.slot WHERE t.branch=? AND o.result IS NOT NULL ORDER BY t.slot",
            (branch,)):
        job, result = json_words.loads(job), json_words.loads(result)
        if result.get("proof") is not None:
            proof = result["proof"]
            derivation = None
            if proof["profile"] == rowmap.PROFILE or job.get("derivation_format") == EDGE_FORMAT:
                # Roots can change as a receipt travels. Pin the exact input
                # derivation by its proof bytes and statement instead.
                derivation = {"sources": [_receipt_id(s) for s in job["sources"]], "residual": None}
                if job.get("pin_proofs"):
                    derivation["pin_proofs"] = True
                if job["question"]["claim"]["cases"]:
                    delta = json_words.loads(reply)
                    derivation["residual"] = _receipt_id({"claim": delta["question"]["claim"], "proof": delta["proof"]})
                    if delta["proof"]["profile"] != common.PROFILE:
                        # Contraction can elide the root of an older exact
                        # residual graph. Ordinary donor leaves survive inline.
                        derivation["residual_proof"] = delta["proof"]
            yield job["target"], result, proof, derivation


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
    for q, result, proof, derivation in _records(store, branch):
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
        record = {"source": source, "ticket": ticket, "fact": fact, "rule": rule,
                  "donor": {"world": q["world"], "root": q["root"]}, "claim": claim, "proof": proof, "route": []}
        if derivation is not None:
            record["derivation"] = derivation
        yield record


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
    fields(item, ["source", "ticket", "fact", "donor", "rule", "claim", "proof", "route"], ["derivation"])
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
    seen = {(parent["world"], parent["root"])} if parent is not None else set()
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


def _receipt_id(receipt):
    return digest([receipt["claim"], receipt["proof"]])


def _available_at(prior, child, image):
    # Routes share a terminal segment because both records are being sent
    # in the same seal. Extra hops must precede the child's custody.
    route = child["route"]
    old_route = prior["route"]
    if len(old_route) < len(route) or old_route[-len(route):] != route:
        return False
    old, new = prior["ticket"], child["ticket"]
    if old["revision"] > new["revision"]:
        return False
    if len(old_route) == len(route):
        if old["epoch"] > new["epoch"] or (old["revision"], old["epoch"]) == (new["revision"], new["epoch"]):
            return False
    else:
        handoff = old_route[-len(route) - 1]
        if _pin(handoff) != new["origin"] or handoff["revision"] > new["revision"]:
            return False
    if prior["fact"] != child["fact"] or prior["donor"] != child["donor"]:
        return False
    fact = child["fact"]
    _, start = _occurrence(_prefix(image, old["revision"]), fact)
    _, end = _occurrence(_prefix(image, new["revision"]), fact)
    return (packed(start) == packed(end) and
            all(turn["status"] == "family-wait" for turn in image["turns"][old["revision"]:new["revision"]]))


def _residual_graph(claim, witness, metadata, nodes):
    identity = metadata["residual"]
    if "residual_proof" in metadata:
        proof = metadata["residual_proof"]
        if proof.get("profile") != transport.PROFILE or digest([claim, proof]) != identity:
            raise Refused("mapped ground has a different residual proof")
        return transport._source_nodes(claim, witness, proof)
    for node in nodes:
        if "picks" in node and node["claim"] == claim:
            proof = {"profile": common.PROFILE, "event_sha256": node["event_sha256"], "picks": node["picks"]}
            if digest([claim, proof]) == identity:
                return [node]
    raise Refused("mapped ground lacks its addressed residual proof")


def _check_derivation(item, registry, image):
    profile = item["proof"]["profile"]
    if profile == common.PROFILE:
        if "derivation" in item:
            raise Refused("a direct membership leaf cannot cite transport sources")
        return
    if profile == transport.PROFILE and "derivation" not in item:
        # A donor can supply an exact theorem directly. Legacy projected
        # receipts can also lack a durable account of the scoped steps.
        return
    meta = fields(item.get("derivation"), ["sources", "residual"], ["residual_proof", "pin_proofs"])
    if "pin_proofs" in meta and meta["pin_proofs"] is not True:
        raise Refused("invalid explicit proof selection marker")
    sources = []
    refs = sequence(meta["sources"], "mapped ground source references")
    if len(refs) >= transport.MAX_NODES:
        raise Refused("too many source receipts for a ground proof")
    for key in refs:
        scoped_lineage._hash(key)
        prior = registry.get(key)
        if prior is None or not _available_at(prior, item, image):
            raise Refused("ground source unavailable at its issuing cut")
        sources.append(prior)
    claim, witness = item["claim"], item["fact"][2]
    target = dict(item["donor"], caller=item["ticket"]["world"], branch=item["ticket"]["branch"],
                  candidate=witness, claim=claim)
    maps = item["rule"].get("row_maps")
    selected, edges = scoped_ground_candle.projection_edges(target, sources, maps)
    if selected != sources:
        raise Refused("ground did not use the selected source receipts")
    graphs = [transport._source_nodes(s["claim"], witness, s["proof"]) for s in sources]
    actual = item["proof"]["nodes"]
    declared = {edge["target"] for edge in maps or []}
    mapped = any(edge is not None and row[0] in declared for row, edge in zip(claim["cases"], edges))
    pending = [(i, row) for i, row in enumerate(claim["cases"]) if edges[i] is None]
    if pending:
        expected = {"scope": scoped_ground_candle.delta_scope(target, sources, maps, pin_proofs=meta.get("pin_proofs", False)),
                    "cases": [row for _, row in pending]}
        graphs.append(_residual_graph(expected, witness, meta, actual))
        for row_index, (index, row) in enumerate(pending):
            edges[index] = [len(sources), row_index, list(range(len(row[1])))]
    elif meta["residual"] is not None or "residual_proof" in meta:
        raise Refused("ground cites an unnecessary donor receipt")
    # Byte-for-byte graph identity is stronger than conclusion equality:
    # [0,0] and [0,1] can prove the same sequent on repeated alternatives.
    selected_edges = [(i, row, slots if mapped else None) for i, row, slots in edges]
    target_graph = actual[:-1] + [dict(actual[-1], event_sha256=None)]
    for contract in (False, True):
        if transport.projection_nodes(claim, graphs, selected_edges, contract=contract) == target_graph:
            return
    raise Refused("ground proof graph differs from its historically authorized row maps")


def validate(archive, store=None):
    origins = sequence(archive.get("ground_origins", []), "sealed ground origins")
    seen = set()
    for item in origins:
        _at_publication(item, archive, store)
        key = digest(item["claim"])
        if key in seen:
            raise Refused("duplicate ground origin in scoped seal")
        seen.add(key)
    if any(item["proof"]["profile"] == rowmap.PROFILE or "derivation" in item for item in origins):
        registry = {_receipt_id(item): item for item in origins}
        hops = {}
        for item in origins:
            for hop in item["route"]:
                pin = (hop["world"], hop["root"])
                if hops.setdefault(pin, hop) != hop:
                    raise Refused("inconsistent publication in mapped origin custody")
            _check_derivation(item, registry, archive["image"])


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
