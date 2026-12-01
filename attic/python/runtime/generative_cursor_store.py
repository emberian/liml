"""Transfer unopened generative checkpoints and resume them at an addressed receiving cut.

The private mesh obtains derivations at the original producing vat. An alias stores
only the source checkpoint. Every issue checks the current local scoped ticket
and obtains grants at this vat inside the branch registration transaction.
"""
import re

from calculus.notation import fields, nat, sequence
from . import generative_cursor as cursor, generative_publication as publication
from .capsule_store import digest, packed
from .environment_witness import insert
from .language import decimal_text
from .vat import Refused


ALIAS = "generative-cursor-alias/1"
PARENT = "generative-cursor-resume/1"
OPS = frozenset({"park-generative-cursor", "export-generative-cursor", "install-generative-cursor",
                 "request-generative-resume", "derive-generative-resume", "issue-generative-resume"})


def _match(actual, expected, detail):
    if packed(actual) != packed(expected):
        raise Refused(detail)


def _pin(record):
    return {name: nat(record[name]) for name in ("world", "root")}


def _at(store, root):
    """Follow a local address only. An imported address retains its original author."""
    record = store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))
    here = {"world": store.world, "root": root}
    if not isinstance(record, dict) or record.get("kind") not in (cursor.KIND, ALIAS):
        raise Refused("the addressed root does not hold a generative checkpoint")
    _match(_pin(record), here, "cursor has a different physical world or root")
    if record["kind"] == cursor.KIND:
        return cursor.validate(record)
    checkpoint = cursor.validate(record["checkpoint"])
    _match(record["origin"], _pin(checkpoint), "cursor alias names a different producing root")
    return checkpoint


def _export(store, root):
    checkpoint = _at(store, root)
    body = {"world": store.world, "root": root, "origin": _pin(checkpoint), "checkpoint": checkpoint}
    return {**body, "digest": digest(body)}


def _install(store, root, envelope):
    fields(envelope, ["world", "root", "origin", "checkpoint", "digest"])
    sender = _pin(envelope)
    checkpoint = cursor.validate(envelope["checkpoint"])
    origin = _pin(checkpoint)
    _match(envelope["origin"], origin, "cursor transfer names a different author")
    if envelope["digest"] != digest({k: v for k, v in envelope.items() if k != "digest"}):
        raise Refused("cursor transfer differs from the exported bytes")
    if sender["world"] == store.world:
        _match(envelope, _export(store, sender["root"]), "transfer differs from the local sending root")
    if origin["world"] == store.world:
        _match(checkpoint, cursor.at_root(store, origin["root"]), "transfer differs from local author record")
    here = {"world": store.world, "root": root}
    if here != origin:
        insert(store, {"kind": ALIAS, **here, "origin": origin, "checkpoint": checkpoint})
    return {**here, "origin": origin, "checkpoint_digest": digest(checkpoint)}


def _options(extension, regraft, further):
    publication._extend(extension)
    if regraft is not None:
        fields(regraft, ["spine", "declarations", "arguments", "values"])
        for name in ("spine", "declarations", "arguments"):
            sequence(regraft[name], name)
        publication._words(regraft["values"], "regraft values")
    for row in sequence(further, "further key contractions"):
        fields(row, ["occurrence"], ["intermediate"])
        publication._words(row["occurrence"], "key occurrence")
        if "intermediate" in row and not publication._words(row["intermediate"], "requested intermediate"):
            raise Refused("a requested intermediate must carry its exact term words")


def _question(q):
    fields(q, ["world", "root", "branch", "origin", "owner_digest", "checkpoint_digest",
               "extension", "regraft", "further"])
    _pin(q)
    nat(q["branch"])
    _pin(fields(q["origin"], ["world", "root"]))
    for name in ("owner_digest", "checkpoint_digest"):
        if not isinstance(q[name], str) or not re.fullmatch("[0-9a-f]{64}", q[name]):
            raise Refused("cursor question requires a checkpoint and owner digest")
    _options(q["extension"], q["regraft"], q["further"])
    return q


def _prepare(store, root, checkpoint, branch, owner, extension, regraft, further):
    from .generative_vat import _owner_current
    if (not isinstance(owner, dict) or type(owner.get("branch")) is not int
            or not _owner_current(store, owner)):
        raise Refused("the receiving scoped owner changed cut")
    return _question({"world": store.world, "root": root, "branch": nat(branch), "origin": _pin(checkpoint),
                      "checkpoint_digest": digest(checkpoint), "owner_digest": digest(owner),
                      "extension": extension, "regraft": regraft, "further": further})


def _derivation(checkpoint, q, item):
    """Match the entire request, leaving only unspecified new intermediates to the producer."""
    required = {"kind", "world", "root", "source", "manifest", "steps", "extension", "regraft"}
    if not isinstance(item, dict) or not required <= item.keys():
        raise Refused("expected an ordinary checked source publication from the cursor author")
    if item["kind"] != publication.KIND or nat(item["world"]) != q["origin"]["world"]:
        raise Refused("the cursor derivation belongs to another producing vat")
    _match(item["source"], checkpoint["source"], "the derived publication uses a different source")
    _match(fields(item["manifest"], ["source", "native"])["source"], checkpoint["manifest"],
           "the derived publication uses a different source checker")
    for name in ("extension", "regraft"):
        _match(item[name], q[name], "the derived publication changes the requested " + name)
    steps = sequence(item["steps"], "derived key trace")
    prefix = checkpoint["steps"]
    _match(steps[:len(prefix)], prefix, "the derived publication changes the parked reduction trace")
    later = steps[len(prefix):]
    if len(later) != len(q["further"]):
        raise Refused("the derived publication changes the number of requested contractions")
    for requested, actual in zip(q["further"], later):
        fields(actual, ["occurrence", "intermediate"])
        for name, value in requested.items():
            _match(actual[name], value, "the derived publication changes a requested " + name)


def _derive(store, q):
    if q["origin"]["world"] != store.world:
        raise Refused("only the original producing vat can derive this continuation")
    root = q["origin"]["root"]
    checkpoint = cursor.at_root(store, root)
    _match(digest(checkpoint), q["checkpoint_digest"], "request names a different producer checkpoint")
    item = cursor.derive(store, root, q["extension"], regraft=q["regraft"], further=q["further"])
    _derivation(checkpoint, q, item)
    return {"question": q, "publication": item}


def _issue(store, q, owner, item):
    from .generative_vat import admit_resumption
    if q["world"] != store.world:
        raise Refused("a cursor resumption must issue in its addressed receiving vat")
    checkpoint = _at(store, q["root"])
    current = _prepare(store, q["root"], checkpoint, q["branch"], owner, q["extension"], q["regraft"], q["further"])
    _match(q, current, "cursor question differs from the receiving root or current owner")
    _derivation(checkpoint, q, item)
    if q["origin"]["world"] == store.world:
        _match(item, publication.at_root(store, nat(item["root"])), "derived bytes differ from the local publication")
    origin = {"kind": PARENT, "world": store.world, "root": q["root"], "origin": q["origin"],
              "checkpoint_digest": q["checkpoint_digest"], "question_digest": digest(q)}
    registration = {"op": "issue-generative-resume", "question": q, "publication": nat(item["root"])}
    return admit_resumption(store, q["branch"], owner, item, origin, registration)


def handle(store, req):
    op = req["op"]
    if op == "park-generative-cursor":
        fields(req, ["op", "document"])
        return cursor.park(store, req["document"])
    if op == "derive-generative-resume":
        fields(req, ["op", "question"])
        # The issuer's checked publication owns its transaction. Its checkpoint is immutable.
        return _derive(store, _question(req["question"]))
    if op == "export-generative-cursor":
        fields(req, ["op", "root"])
        with store.transaction(read=True):
            return _export(store, nat(req["root"]))
    if op == "install-generative-cursor":
        fields(req, ["op", "root", "envelope"])
        with store.transaction():
            return _install(store, nat(req["root"]), req["envelope"])
    if op == "request-generative-resume":
        fields(req, ["op", "root", "branch", "owner", "extension"], ["regraft", "further"])
        with store.transaction(read=True):
            root = nat(req["root"])
            return _prepare(store, root, _at(store, root), req["branch"], req["owner"], req["extension"],
                            req.get("regraft"), req.get("further", []))
    if op == "issue-generative-resume":
        fields(req, ["op", "owner", "question", "publication"])
        with store.transaction():
            return _issue(store, _question(req["question"]), req["owner"], req["publication"])
    raise Refused("unknown generative cursor operation")
