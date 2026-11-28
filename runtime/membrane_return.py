"""Stage and compare-and-swap a returned membrane at its originating custodian.

An opening may restrict enactment to one transferable remote writer. The
origin records each consumed generation so retries recover its decision.
"""

from calculus.notation import fields, nat
from . import escrow, foliation, foliation_store, json_words
from .capsule_store import packed
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_returns (
  branch TEXT NOT NULL, root TEXT NOT NULL, opening TEXT NOT NULL, receipt TEXT,
  PRIMARY KEY(branch,root)
);
CREATE TABLE IF NOT EXISTS membrane_writer_claims (
  branch TEXT NOT NULL, root TEXT NOT NULL, generation TEXT NOT NULL, holder TEXT NOT NULL, transfer TEXT,
  PRIMARY KEY(branch,root,generation)
);
"""


def _source(store, branch, root):
    origin = dict(world=store.world, branch=decimal_integer(branch), root=root)
    source = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if (source is None or source.get("kind") != "membrane-source"
            or packed(source.get("source")) != packed(origin)):
        raise ValueError("membrane return requires a source published by this owner branch")
    return source


def _encumbrance(store, branch, key):
    # Escrow has a separate witness-consuming settlement rule even while the
    # target is empty. A staged foliation also has its own live obligations.
    if escrow.offer_at(store, key) is not None:
        return "escrow"
    proposal = store.state(branch).get("proposal")
    if proposal and proposal.get("outcome") is None and proposal["key"] == key:
        return "proposal"
    return None


def _holder(store, value):
    fields(value, ["world", "branch"])
    holder = dict(world=nat(value["world"]), branch=nat(value["branch"]))
    if holder["world"] == store.world:
        raise ValueError("membrane writer must be at a separate custodian")
    return holder


def _issue(store, address, holder, generation):
    store.db.execute("INSERT INTO membrane_writer_claims(branch,root,generation,holder) VALUES (?,?,?,?)",
                     (*address, decimal_text(generation), packed(holder)))
    return dict(holder, generation=generation)


def open_return(store, branch, req):
    fields(req, ["op", "branch", "root", "key"], ["writer"])
    root, key = nat(req["root"]), nat(req["key"])
    holder = _holder(store, req["writer"]) if "writer" in req else None
    source = _source(store, branch, root)["source"]
    existing = store.one("SELECT opening FROM membrane_returns WHERE branch=? AND root=?",
                         branch, decimal_text(root))
    if existing is not None:
        if existing["key"] != key:
            raise ValueError("this source already stages a different protected target")
        if existing.get("writer") != (dict(holder, generation=0) if holder else None):
            raise ValueError("this source already staged different initial writer terms")
        return dict(existing, duplicate=True)

    policy = foliation_store.grant(store, branch, key)
    reason = _encumbrance(store, branch, key)
    if not policy["active"] or reason is not None:
        return dict(op=req["op"], status="refused", reason=reason or "revoked", source=source, key=key)
    head = foliation_store.target(store, key)
    opening = dict(op=req["op"], status="opened", source=source, key=key,
                   epoch=policy["epoch"], version=head["version"] if head else 0, duplicate=False)
    if holder:
        opening["writer"] = _issue(store, (branch, decimal_text(root)), holder, 0)
    store.db.execute("INSERT INTO membrane_returns(branch,root,opening) VALUES (?,?,?)",
                     (branch, decimal_text(root), packed(opening)))
    store.event(branch, **opening)
    return opening


def _authority_refusal(store, branch, opening, metadata):
    key = opening["key"]
    head = foliation_store.target(store, key)
    version = head["version"] if head is not None else 0
    policy = foliation_store.grant(store, branch, key)
    actor = decimal_integer(branch)
    captured = [store.world, actor, key, opening["epoch"]]
    live = [store.world, actor, key, policy["epoch"]]
    code, _ = foliation.regraft_decision(store.kernel, captured, live, policy["active"],
                                         opening["version"], version, "all", [], [])
    if code != 0:
        reason = {1: "identity", 2: "revoked", 3: "version"}[code]
        return dict(metadata, status="conflict" if code == 3 else "refused", reason=reason,
                    epoch=policy["epoch"], expected=opening["version"], observed=version)
    reason = _encumbrance(store, branch, key)
    if reason is not None:
        return dict(metadata, status="refused", reason=reason)
    return None


def _claim(store, address, generation, candidate, successor):
    """An unconsumed generation names one holder; an exact move can be replayed."""
    row = store.db.execute("SELECT holder,transfer FROM membrane_writer_claims "
                           "WHERE branch=? AND root=? AND generation=?",
                           (*address, decimal_text(generation))).fetchone()
    if row is None:
        return None, None
    if row[1] is None:
        return json_words.loads(row[0]), None
    saved = json_words.loads(row[1])
    if (successor is not None and saved["candidate"] == candidate
            and saved["writer"] == dict(successor, generation=generation + 1)):
        return None, dict(saved, duplicate=True)
    return None, None


def _move_writer(store, address, opening, metadata, writer, successor, generation):
    branch, root = address
    refused = _authority_refusal(store, branch, opening, metadata)
    if refused is not None:
        return refused
    next_writer = _issue(store, address, successor, generation + 1)
    moved = dict(metadata, status="delegated", generation=generation, previous=writer,
                 writer=next_writer, duplicate=False)
    store.db.execute("UPDATE membrane_writer_claims SET transfer=? WHERE branch=? AND root=? AND generation=?",
                     (packed(moved), branch, root, decimal_text(generation)))
    store.event(branch, **moved)
    return moved


def accept_return(store, branch, req):
    from . import membrane_store

    fields(req, ["op", "branch", "root", "candidate"], ["generation", "delegate"])
    root = nat(req["root"])
    generation = nat(req["generation"]) if "generation" in req else None
    successor = _holder(store, req["delegate"]) if "delegate" in req else None
    candidate = fields(req["candidate"], ["world", "root"])
    world, candidate_root = nat(candidate["world"]), nat(candidate["root"])
    if world == store.world:
        raise ValueError("membrane return requires a candidate delivered from another custodian")
    source = _source(store, branch, root)
    address = branch, decimal_text(root)
    saved = store.db.execute("SELECT opening,receipt FROM membrane_returns WHERE branch=? AND root=?",
                             address).fetchone()
    if saved is None:
        raise ValueError("this membrane source has no locally staged return")
    opening = json_words.loads(saved[0])
    key = opening["key"]
    metadata = dict(op=req["op"], source=source["source"], candidate=candidate, key=key)
    writer = None
    if "writer" in opening:
        if generation is None:
            return dict(metadata, status="refused", reason="writer-required")
        writer, replay = _claim(store, address, generation, candidate, successor)
        if replay is not None:
            return replay
    elif generation is not None or successor is not None:
        return dict(metadata, status="refused", reason="unclaimed")
    if saved[1] is not None:
        receipt = json_words.loads(saved[1])
        if not successor and receipt["candidate"] == candidate and receipt.get("generation") == generation:
            return dict(receipt, duplicate=True)
        return dict(op=req["op"], status="conflict", reason="already-committed",
                    source=source["source"], candidate=candidate, winner=receipt["candidate"])

    if generation is not None and writer is None:
        return dict(metadata, status="refused", reason="stale-writer")
    image = membrane_store.imported_image(store, world, candidate_root)
    if image is None:
        raise ValueError("membrane return candidate has no admitted publication at this origin")
    if (image.get("kind") != "membrane" or (image["world"], image["root"]) != (world, candidate_root)
            or packed(image["source"]) != packed(source["source"])
            or packed(image["original"]) != packed(source)):
        raise ValueError("returned membrane differs from its original publication or residual program")

    if writer is not None and writer != {"world": world, "branch": image["branch"]}:
        return dict(metadata, status="refused", reason="writer")

    if successor is not None:
        return _move_writer(store, address, opening, metadata, writer, successor, generation)

    ready = membrane_store.verify_image(store, image)
    if ready["status"] != "ready":
        return dict(metadata, status=ready["status"], decision=ready)
    if nat(ready["key"]) != key:
        return dict(metadata, status="refused", reason="key", proposed=ready["key"])
    if nat(ready["version"]) != opening["version"]:
        return dict(metadata, status="conflict", reason="proposed-version",
                    expected=opening["version"], proposed=ready["version"])
    value = nat(ready["value"])
    refused = _authority_refusal(store, branch, opening, metadata)
    if refused is not None:
        return refused

    target = dict(kind="membrane-return", key=key, version=opening["version"] + 1, value=value,
                  actor=decimal_integer(branch), epoch=opening["epoch"], source=source["source"], candidate=candidate,
                  citations=ready["citations"])
    receipt = dict(metadata, status="committed", target=target, duplicate=False)
    if writer is not None:
        target["writer"] = dict(writer, generation=generation)
        receipt.update(generation=generation, closed_generation=generation + 1)
    store.db.execute("INSERT OR REPLACE INTO guarded_targets VALUES (?,?)", (decimal_text(key), packed(target)))
    store.db.execute("UPDATE membrane_returns SET receipt=? WHERE branch=? AND root=?", (packed(receipt), *address))
    store.event(branch, **receipt)
    return receipt
