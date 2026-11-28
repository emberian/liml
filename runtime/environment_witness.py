"""Admit a closed Candle derivation as an explicitly interpreted primitive read."""
from candle import common
from calculus.notation import fields, nat
from .capsule_store import packed
from .environment_queries import LeafAnswer
from .language import decimal_text
from .vat import Refused


def claim(value):
    fields(value, ["scope", "cases"])
    common.validate_claim(value["scope"], value["cases"])
    if not value["cases"]:
        raise Refused("a primitive witness needs at least one case")
    return value


def publish(store, req):
    """Seal the offered bytes. Replaying them is an obligation at their point of use."""
    fields(req, ["op", "root", "claim", "witness", "certificate"])
    root = nat(req["root"])
    content = {"kind": "environment-witness", "world": store.world, "root": root,
               "claim": claim(req["claim"]), "witness": nat(req["witness"]),
               "certificate": req["certificate"]}
    with store.transaction():
        prior = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
        if prior is None:
            store.db.execute("INSERT INTO roots VALUES (?,?)", (decimal_text(root), packed(content)))
        elif packed(prior) != packed(content):
            raise Refused("immutable root already has different contents")
    return {"world": store.world, "root": root}


def read(store, root, expected):
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if (not isinstance(item, dict) or item.get("kind") != "environment-witness"
            or item["world"] != store.world or item["root"] != root
            or packed(item["claim"]) != packed(expected)):
        raise Refused("witness root differs from the receiving query interpretation")
    witness = nat(item["witness"])
    event = common.verify(**expected, witness=witness, certificate=item["certificate"])
    return LeafAnswer(witness, (store.world, root, 1, int(event, 16)))
