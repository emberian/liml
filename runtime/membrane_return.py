"""Stage and compare-and-swap a returned membrane at its originating custodian."""

from calculus.notation import fields, nat
from . import escrow, foliation, foliation_store, json_words
from .capsule_store import packed
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_returns (
  branch TEXT NOT NULL, root TEXT NOT NULL, opening TEXT NOT NULL, receipt TEXT,
  PRIMARY KEY(branch,root)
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


def open_return(store, branch, req):
    fields(req, ["op", "branch", "root", "key"])
    root, key = nat(req["root"]), nat(req["key"])
    source = _source(store, branch, root)["source"]
    existing = store.one("SELECT opening FROM membrane_returns WHERE branch=? AND root=?",
                         branch, decimal_text(root))
    if existing is not None:
        if existing["key"] != key:
            raise ValueError("this source already stages a different protected target")
        return dict(existing, duplicate=True)

    policy = foliation_store.grant(store, branch, key)
    reason = _encumbrance(store, branch, key)
    if not policy["active"] or reason is not None:
        return dict(op=req["op"], status="refused", reason=reason or "revoked", source=source, key=key)
    head = foliation_store.target(store, key)
    opening = dict(op=req["op"], status="opened", source=source, key=key,
                   epoch=policy["epoch"], version=head["version"] if head else 0, duplicate=False)
    store.db.execute("INSERT INTO membrane_returns(branch,root,opening) VALUES (?,?,?)",
                     (branch, decimal_text(root), packed(opening)))
    store.event(branch, **opening)
    return opening


def accept_return(store, branch, req):
    from . import membrane_store

    fields(req, ["op", "branch", "root", "candidate"])
    root = nat(req["root"])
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
    if saved[1] is not None:
        receipt = json_words.loads(saved[1])
        if packed(receipt["candidate"]) == packed(candidate):
            return dict(receipt, duplicate=True)
        return dict(op=req["op"], status="conflict", reason="already-committed",
                    source=source["source"], candidate=candidate, winner=receipt["candidate"])

    image = membrane_store.imported_image(store, world, candidate_root)
    if image is None:
        raise ValueError("membrane return candidate has no admitted publication at this origin")
    if (image.get("kind") != "membrane" or (image["world"], image["root"]) != (world, candidate_root)
            or packed(image["source"]) != packed(source["source"])
            or packed(image["original"]) != packed(source)):
        raise ValueError("returned membrane differs from its original publication or residual program")

    key = opening["key"]
    metadata = dict(op=req["op"], source=source["source"], candidate=candidate, key=key)
    ready = membrane_store.verify_image(store, image)
    if ready["status"] != "ready":
        return dict(metadata, status=ready["status"], decision=ready)
    if nat(ready["key"]) != key:
        return dict(metadata, status="refused", reason="key", proposed=ready["key"])
    if nat(ready["version"]) != opening["version"]:
        return dict(metadata, status="conflict", reason="proposed-version",
                    expected=opening["version"], proposed=ready["version"])
    value = nat(ready["value"])
    head = foliation_store.target(store, key)
    version = head["version"] if head is not None else 0
    policy = foliation_store.grant(store, branch, key)
    actor = decimal_integer(branch)
    captured = [store.world, actor, key, opening["epoch"]]
    live = [store.world, actor, key, policy["epoch"]]
    # The telescope verifier has already checked the actual issued tickets
    # against its computed questions. This native decision supplies the grant
    # generation and shared-head comparison under the origin's write lock.
    code, _ = foliation.regraft_decision(store.kernel, captured, live, policy["active"],
                                         opening["version"], version, "all", [], [])
    if code != 0:
        reason = {1: "identity", 2: "revoked", 3: "version"}[code]
        return dict(metadata, status="conflict" if code == 3 else "refused", reason=reason,
                    epoch=policy["epoch"], expected=opening["version"], observed=version)
    reason = _encumbrance(store, branch, key)
    if reason is not None:
        return dict(metadata, status="refused", reason=reason)

    target = dict(kind="membrane-return", key=key, version=version + 1, value=value, actor=actor,
                  epoch=policy["epoch"], source=source["source"], candidate=candidate,
                  citations=ready["citations"])
    receipt = dict(metadata, status="committed", target=target, duplicate=False)
    store.db.execute("INSERT OR REPLACE INTO guarded_targets VALUES (?,?)", (decimal_text(key), packed(target)))
    store.db.execute("UPDATE membrane_returns SET receipt=? WHERE branch=? AND root=?", (packed(receipt), *address))
    store.event(branch, **receipt)
    return receipt
