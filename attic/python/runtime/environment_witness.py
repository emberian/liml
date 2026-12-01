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


def record(store, root, expected, witness, proof):
    return {"kind": "environment-witness", "world": store.world, "root": nat(root),
            "claim": claim(expected), "witness": nat(witness), "certificate": proof}


def insert(store, content):
    address = decimal_text(content["root"])
    prior = store.one("SELECT content FROM roots WHERE id=?", address)
    if prior is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (address, packed(content)))
    elif packed(prior) != packed(content):
        raise Refused("immutable root already has different contents")


def publish(store, req):
    """Seal the offered bytes. Replaying them is an obligation at their point of use."""
    fields(req, ["op", "root", "claim", "witness", "certificate"])
    root = nat(req["root"])
    content = record(store, root, req["claim"], req["witness"], req["certificate"])
    with store.transaction():
        insert(store, content)
    return {"world": store.world, "root": root}


def at_root(store, root):
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if (not isinstance(item, dict) or item.get("kind") != "environment-witness"
            or item["world"] != store.world or item["root"] != root):
        raise Refused("expected a local environment witness publication")
    return item


def replay(item, expected):
    if packed(item["claim"]) != packed(expected):
        raise Refused("witness root differs from the receiving query interpretation")
    witness = nat(item["witness"])
    event = common.verify(**expected, witness=witness, certificate=item["certificate"])
    return LeafAnswer(witness, (item["world"], item["root"], 1, int(event, 16)))


def read(store, root, expected):
    return replay(at_root(store, root), expected)
