"""Replay the typed field checkpoints and every transport in a regraft ancestry."""

from itertools import zip_longest

from calculus.check import check
from calculus.notation import fields, nat
from . import growing_requests as growth
from .capsule_store import packed
from .language import decimal_text


def admit(store, source, base, schema, program, cut):
    return check({"op": "regraft-fields", "archive": source["archive"],
                  "historical_facts": source["last_cut"]["facts"], "facts": cut["facts"],
                  "target": {"issued": base["issued"], "reply": base["answer"]["reply"], "schema": schema},
                  "transport": program}, kernel=store.kernel)


def _links(image):
    """Walk the unique predecessor chain; each sealed world/root appears at most once."""
    seen = set()
    while True:
        fields(image, ["world", "branch", "root", "base", "schema", "revision", "archive", "last_cut"],
               ["input_runs", "regraft", "origin", "forecast_guard", "forecast_receipts", "forecast_offer"])
        address = nat(image["world"]), nat(image["root"])
        nat(image["branch"])
        if address in seen:
            raise ValueError("field ancestry contains a repeated source pin")
        seen.add(address)
        yield image
        if "regraft" not in image:
            break
        edge = fields(image["regraft"], ["source", "program", "cut"])
        image = edge["source"]


def _contents(image):
    # Serialize each link separately so comparing a source against its known
    # pin does not recurse through the ancestry or coerce JSON booleans to ints.
    for link in _links(image):
        content = {k: v for k, v in link.items() if k != "regraft"}
        if "regraft" in link:
            content["regraft"] = {k: v for k, v in link["regraft"].items() if k != "source"}
        yield packed(content)


def _check_pin(store, image, *, require_local):
    world, root = image["world"], decimal_text(image["root"])
    if world == store.world:
        pin = store.one("SELECT content FROM roots WHERE id=?", root)
        if pin is None and not require_local:
            return
        if pin is None or pin["kind"] != "fields":
            raise ValueError("field ancestor has no matching local publication")
        known = pin["archive"]
    else:
        known = store.one("SELECT image FROM field_imports WHERE world=? AND root=?", decimal_text(world), root)
    if known is not None and any(a != b for a, b in zip_longest(_contents(known), _contents(image))):
        raise ValueError("field ancestor differs from its pinned publication")


def _check_cut(store, cut, versions):
    fields(cut, ["world", "version", "facts"])
    world, version = nat(cut["world"]), nat(cut["version"])
    prior = versions.get(world)
    if prior is not None:
        if version < prior["version"]:
            raise ValueError("field genealogy reverses two cuts of the same custodian")
        if version == prior["version"] and packed(cut["facts"]) != packed(prior["facts"]):
            raise ValueError("field genealogy gives the same cut two fact tables")
    versions[world] = cut
    if world == store.world and packed(growth.current_cut(store, version)["facts"]) != packed(cut["facts"]):
        raise ValueError("field cut differs from the custodian's recorded version")


def verify(store, image):
    """Verify each source before its successor, returning the tip's native checkpoint."""
    from .field_store import check_inherited_guard, check_receipt, verify_checkpoint

    chain = list(_links(image))
    versions = {}
    for node in reversed(chain):
        # A new child may seal its current local candidate in this transaction.
        # Any pin already occupied, including the tip, must match in full.
        _check_pin(store, node, require_local=node is not image)
        if "regraft" in node:
            _check_cut(store, node["regraft"]["cut"], versions)
        for receipt in node.get("forecast_receipts", []):
            _check_cut(store, receipt["cut"], versions)
        _check_cut(store, node["last_cut"], versions)
        historical = verify_checkpoint(store, node)
        if "regraft" not in node:
            continue
        edge = node["regraft"]
        if edge["cut"]["world"] != node["base"]["world"]:
            raise ValueError("regraft cut belongs to another target custodian")
        moved = admit(store, edge["source"], node["base"], node["schema"], edge["program"], edge["cut"])
        if moved["status"] != "awaiting-field":
            raise ValueError("transport does not reproduce an open target at the regraft cut")
        check_receipt(node["base"], moved)
        prefix = moved["mapped_fields"]
        if len(prefix) != edge["source"]["revision"] or prefix != historical["received_fields"][:len(prefix)]:
            raise ValueError("transport produces a different inherited field prefix")
        if any(item["index"] < len(prefix) for item in node.get("input_runs", [])):
            raise ValueError("a direct field input claims an inherited transport index")
        if any(item["revision"] < len(prefix) for item in node.get("forecast_receipts", [])):
            raise ValueError("a direct forecast receipt claims an inherited transport index")
        check_inherited_guard(edge["source"], node, direct="origin" not in node)
    return historical
