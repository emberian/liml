"""Stage a returned membrane at its originating custodian and ask the worker to commit it.

An opening may restrict enactment to one transferable remote writer. The
store's worker holds that writer and its generation as the custody of one
endpoint, and holds the grant and the protected target. This module sends the
requests and keeps the receipts that answer an exact retry.
"""

from calculus.notation import fields, nat
from . import escrow, foliation_store, json_words
from .capsule_store import packed
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_returns (
  branch TEXT NOT NULL, root TEXT NOT NULL, opening TEXT NOT NULL, receipt TEXT,
  PRIMARY KEY(branch,root)
);
CREATE TABLE IF NOT EXISTS membrane_writer_transfers (
  branch TEXT NOT NULL, root TEXT NOT NULL, generation TEXT NOT NULL, transfer TEXT NOT NULL,
  PRIMARY KEY(branch,root,generation)
);
"""

# The session of an endpoint whose return is open. The empty session closes it.
OPEN = [1]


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


def _endpoint(store, branch, root):
    return store.live.name("membrane-writer", decimal_integer(branch), root)


def _writer(store, holder):
    return store.live.name("holder", holder["world"], holder["branch"])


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

    epoch, _ = foliation_store.grant(store, branch, key)
    version = foliation_store.version(store, key)
    reason = _encumbrance(store, branch, key) or foliation_store.refusal(store, branch, key, epoch, version)[0]
    if reason is not None:
        return dict(op=req["op"], status="refused", reason=reason, source=source, key=key)
    opening = dict(op=req["op"], status="opened", source=source, key=key,
                   epoch=epoch, version=version, duplicate=False)
    if holder:
        endpoint = _endpoint(store, branch, root)
        if not store.live.change("claim", endpoint, _writer(store, holder), OPEN):
            raise ValueError("this source already has a writer")
        opening["writer"] = dict(holder, generation=store.live.read("owner_read", endpoint)[1])
    store.db.execute("INSERT INTO membrane_returns(branch,root,opening) VALUES (?,?,?)",
                     (branch, decimal_text(root), packed(opening)))
    store.event(branch, **opening)
    return opening


def _refused(store, branch, opening, metadata, reason, observed):
    epoch, _ = foliation_store.grant(store, branch, opening["key"])
    return dict(metadata, status="conflict" if reason == "version" else "refused", reason=reason,
                epoch=epoch, expected=opening["version"], observed=observed)


def _saved_transfer(store, address, generation, candidate, successor):
    """The receipt of this exact move, when it was already made."""
    row = store.db.execute("SELECT transfer FROM membrane_writer_transfers "
                           "WHERE branch=? AND root=? AND generation=?",
                           (*address, decimal_text(generation))).fetchone()
    if row is None or successor is None:
        return None
    saved = json_words.loads(row[0])
    if saved["candidate"] == candidate and {k: saved["writer"][k] for k in ("world", "branch")} == successor:
        return dict(saved, duplicate=True)
    return None


def _turn(store, endpoint, metadata, presenter, generation, request, argument):
    """Send one custody turn. Return (the new generation, None) or (None, the refusal)."""
    spent = store.live.change(request, endpoint, _writer(store, presenter), generation, argument)
    if spent is not None:
        return spent, None
    # The worker refused. Its head says which word of the turn was wrong.
    held = store.live.read("owner_read", endpoint)[1]
    return None, dict(metadata, status="refused", reason="writer" if held == generation else "stale-writer")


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
    if "writer" in opening:
        if generation is None:
            return dict(metadata, status="refused", reason="writer-required")
        replay = _saved_transfer(store, address, generation, candidate, successor)
        if replay is not None:
            return replay
    elif generation is not None or successor is not None:
        return dict(metadata, status="refused", reason="unclaimed")
    receipt = None if saved[1] is None else json_words.loads(saved[1])
    if (receipt is not None and not successor and receipt["candidate"] == candidate
            and receipt.get("generation") == generation):
        return dict(receipt, duplicate=True)
    # The worker decides whether the opening's grant epoch and target version still stand.
    reason, observed = foliation_store.refusal(store, branch, key, opening["epoch"], opening["version"])
    if reason is not None and receipt is not None:
        return dict(op=req["op"], status="conflict", reason="already-committed",
                    source=source["source"], candidate=candidate, winner=receipt["candidate"])

    image = membrane_store.imported_image(store, world, candidate_root)
    if image is None:
        raise ValueError("membrane return candidate has no admitted publication at this origin")
    if (image.get("kind") != "membrane" or (image["world"], image["root"]) != (world, candidate_root)
            or packed(image["source"]) != packed(source["source"])
            or packed(image["original"]) != packed(source)):
        raise ValueError("returned membrane differs from its original publication or residual program")
    presenter = dict(world=world, branch=image["branch"])
    endpoint = _endpoint(store, branch, root) if "writer" in opening else None

    if successor is not None:
        if reason is not None:
            return _refused(store, branch, opening, metadata, reason, observed)
        reason = _encumbrance(store, branch, key)
        if reason is not None:
            return dict(metadata, status="refused", reason=reason)
        moved, refused = _turn(store, endpoint, metadata, presenter, generation, "delegate",
                               _writer(store, successor))
        if refused is not None:
            return refused
        transfer = dict(metadata, status="delegated", generation=generation, previous=presenter,
                        writer=dict(successor, generation=moved), duplicate=False)
        store.db.execute("INSERT INTO membrane_writer_transfers VALUES (?,?,?,?)",
                         (*address, decimal_text(generation), packed(transfer)))
        store.event(branch, **transfer)
        return transfer

    ready = membrane_store.verify_image(store, image)
    if ready["status"] != "ready":
        return dict(metadata, status=ready["status"], decision=ready)
    if nat(ready["key"]) != key:
        return dict(metadata, status="refused", reason="key", proposed=ready["key"])
    if nat(ready["version"]) != opening["version"]:
        return dict(metadata, status="conflict", reason="proposed-version",
                    expected=opening["version"], proposed=ready["version"])
    value = nat(ready["value"])
    if reason is not None:
        return _refused(store, branch, opening, metadata, reason, observed)
    reason = _encumbrance(store, branch, key)
    if reason is not None:
        return dict(metadata, status="refused", reason=reason)

    target = dict(kind="membrane-return", key=key, value=value, actor=decimal_integer(branch),
                  epoch=opening["epoch"], source=source["source"], candidate=candidate,
                  citations=ready["citations"])
    receipt = dict(metadata, status="committed", duplicate=False)
    if endpoint is not None:
        # Closing the endpoint spends the writer's generation. No later turn is accepted.
        closed, refused = _turn(store, endpoint, metadata, presenter, generation, "advance", [])
        if refused is not None:
            return refused
        target["writer"] = dict(presenter, generation=generation)
        receipt.update(generation=generation, closed_generation=closed)
    receipt["target"] = foliation_store.write(store, branch, key, opening["epoch"], opening["version"], target)
    store.db.execute("UPDATE membrane_returns SET receipt=? WHERE branch=? AND root=?", (packed(receipt), *address))
    store.event(branch, **receipt)
    return receipt
