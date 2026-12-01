"""Immutable issuer replies addressed by the full converted request offer."""

import re

from calculus.notation import fields, nat, sequence
from .json_words import dumps
from .language import decimal_text


def _offer(words):
    row = [nat(n) for n in sequence(words, "conversion offer", 6)]
    if row[1] > 1 or row[2] > 1:
        raise ValueError("conversion offer source and destination ports must be 0 or 1")
    return tuple(row)


def publish(store, root, replies):
    root_id = decimal_text(nat(root))
    rows = {}
    for row in sequence(replies, "conversion replies"):
        fields(row, ["offer", "reply"])
        offer = _offer(row["offer"])
        if offer in rows:
            raise ValueError("duplicate offer in conversion reply publication")
        rows[offer] = nat(row["reply"])
    content = {"kind": "conversion-replies",
               "replies": [{"offer": list(offer), "reply": rows[offer]} for offer in sorted(rows)]}
    previous = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if previous is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root_id, dumps(content)))
    elif previous != content:
        raise ValueError("immutable root already has different contents")
    return True


def _intent(caller, branch, slot):
    return dumps(["flight", nat(caller), nat(branch), nat(slot)])


def recall(store, caller, branch, slot):
    return store.one("SELECT statement FROM answers WHERE intent=?", _intent(caller, branch, slot))


def answer(store, question):
    fields(question, ["caller", "branch", "slot", "world", "root", "offer", "archive"])
    intent = _intent(question["caller"], question["branch"], question["slot"])
    if nat(question["world"]) != store.world:
        raise ValueError("conversion question addressed to another issuer")
    root_id = decimal_text(nat(question["root"]))
    _offer(question["offer"])
    digest = question["archive"]
    if not isinstance(digest, str) or re.fullmatch(r"[0-9a-f]{64}", digest) is None:
        raise ValueError("invalid conversion archive digest")
    previous = store.one("SELECT statement FROM answers WHERE intent=?", intent)
    if previous is not None:
        if previous["question"] != question:
            raise ValueError("conversion slot already names another question")
        return previous
    content = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if content is None or content["kind"] != "conversion-replies":
        raise ValueError("unknown pinned conversion reply publication")
    for row in content["replies"]:
        if row["offer"] == question["offer"]:
            receipt = {"question": question, "reply": row["reply"]}
            store.db.execute("INSERT INTO answers VALUES (?,?)", (intent, dumps(receipt)))
            return receipt
    raise ValueError("no reply for this offer in the pinned publication")
