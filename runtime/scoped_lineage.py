"""Replay successive edits to the waiting client of a scoped checkpoint."""

from copy import deepcopy

from calculus.notation import fields, nat, sequence
from . import scoped_checkpoint
from .capsule_store import digest, first_event, packed
from .language import decimal_text
from .vat import Refused


def entry(ticket, child, prior_program, new_program):
    """Record the edit at the parent's ticket while its issuing branch still owns it."""
    return {"ticket": deepcopy(ticket), "child": [ticket["world"], nat(child)],
            "prior_program": deepcopy(prior_program), "new_program": digest(new_program)}


def _hash(word):
    if not isinstance(word, str) or len(word) != 64 or any(c not in "0123456789abcdef" for c in word):
        raise Refused("invalid scoped lineage digest")


def _ticket(value, prefix):
    required = ["format", "world", "branch", "revision", "epoch", "origin", "authority", "image"]
    fields(value, required + (["lineage"] if prefix else []), ["ground_payments"])
    if value["format"] != "scoped-ticket/1":
        raise Refused("unknown scoped lineage ticket")
    for key in ("world", "branch", "revision", "epoch"):
        nat(value[key])
    for key in ("authority", "image"):
        _hash(value[key])
    if "ground_payments" in value:
        _hash(value["ground_payments"])
    if prefix and value["lineage"] != digest(prefix):
        raise Refused("scoped parent ticket differs from its edit history")


def _custody(scope, origin, prefix, branch_depths):
    address = [nat(scope["world"]), nat(scope["branch"])]
    if prefix and (address == prefix[-1]["child"]) != (origin is None):
        raise Refused("scoped fork birth differs from the claimed custody history")
    if origin is not None:
        fields(origin, ["world", "branch", "root"])
        for word in origin.values():
            nat(word)
        if origin["world"] == scope["world"]:
            raise Refused("scoped parent publication must come from another custodian")
    for endpoint in (scope, origin):
        if endpoint is not None:
            address = (endpoint["world"], endpoint["branch"])
            if branch_depths.setdefault(address, len(prefix)) != len(prefix):
                raise Refused("scoped branch has conflicting edit histories")


def _known_origin(store, origin, image, prefix):
    if origin is None:
        return
    root = decimal_text(origin["root"])
    if origin["world"] == store.world:
        publication = store.one("SELECT content FROM roots WHERE id=?", root)
        if publication is None or publication.get("kind") != "scoped":
            raise Refused("scoped fork cites an unknown local publication")
        archive = publication["archive"]
    else:
        archive = store.one("SELECT archive FROM scoped_imports WHERE world=? AND root=?",
                            decimal_text(origin["world"]), root)
        if archive is None:
            return
    address = {k: archive[k] for k in ("world", "branch", "root")}
    revision = archive["revision"]
    inherited = dict(image, turns=image["turns"][:revision])
    if (address != origin or revision > len(image["turns"]) or packed(archive["image"]) != packed(inherited)
            or packed(archive.get("lineage", [])) != packed(prefix)):
        raise Refused("scoped fork differs from its recorded parent publication")


def _local_split(store, item, prefix, image):
    world, branch = item["child"]
    if world != store.world:
        return
    event = first_event(store, decimal_text(branch))
    if event is None or event.get("op") != "fork-scoped-client":
        raise Refused("unknown local scoped fork")
    registration = event["registration"]
    issued = event["result"]["ticket"]
    if (registration.get("parent") != digest(item["ticket"]) or registration.get("program") != item["new_program"]
            or issued.get("lineage") != digest(prefix + [item]) or issued["image"] != digest(image)
            or [issued["world"], issued["branch"]] != item["child"] or issued["revision"] != len(image["turns"])):
        raise Refused("scoped fork differs from the local registration")


def verify(store, image, lineage, replay_policy, *, archive=None, trace_book=()):
    """Check today's whole run and unwind edits at their original receipt boundaries."""
    sequence(lineage, "scoped edit lineage")
    # A physical branch retains its edit history over its entire lifetime.
    # Carrying a pin can add a new branch address at that same depth.
    branch_depths = {}
    for index, item in enumerate(lineage):
        fields(item, ["ticket", "child", "prior_program", "new_program"])
        _hash(item["new_program"])
        ticket = item["ticket"]
        prefix = lineage[:index]
        _ticket(ticket, prefix)
        _custody(ticket, ticket["origin"], prefix, branch_depths)
        child = tuple(map(nat, sequence(item["child"], "scoped fork child", 2)))
        if child[0] != ticket["world"] or child in branch_depths:
            raise Refused("invalid scoped fork child")
        branch_depths[child] = index + 1
    if archive is not None:
        _custody(archive, archive["parent"], lineage, branch_depths)
    scoped_checkpoint.verify(store.kernel, image, replay_policy, trace_book=trace_book)
    current = image
    for index in reversed(range(len(lineage))):
        item, prefix = lineage[index], lineage[:index]
        ticket = item["ticket"]
        revision = ticket["revision"]
        if revision > len(current["turns"]):
            raise Refused("scoped edit predates its claimed parent revision")
        issued = dict(current, turns=current["turns"][:revision])
        source = issued["source"]
        client = source["client"]
        if digest(client["program"]) != item["new_program"]:
            raise Refused("scoped image differs from its edited program")
        prior = dict(issued, source=dict(source, client=dict(client, program=item["prior_program"])))
        if digest(prior) != ticket["image"]:
            raise Refused("scoped edit differs from its parent image")
        _known_origin(store, ticket["origin"], prior, prefix)
        _local_split(store, item, prefix, issued)
        edited = scoped_checkpoint.edit_client(store.kernel, prior, client["program"], replay_policy, trace_book=trace_book)
        if packed(edited) != packed(issued):
            raise Refused("scoped edit cannot reconstruct the issued client at this cut")
        current = prior
