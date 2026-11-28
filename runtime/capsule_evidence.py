"""Fact cuts and pinned observations for serialized capsule programs.

All operations use the calling Store's transaction. The trusted mesh binds
received offers to the producer's immutable publication. A receiving cut
decides which of those observations may contribute to the native fact table.
"""
import re

from calculus.capsule import observation_words
from calculus.clockview import validate_charts
from calculus.notation import fields, nat, sequence
from .json_words import dumps
from .language import decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS capsule_cuts (
  version TEXT PRIMARY KEY, snapshot TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS capsule_observations (
  producer TEXT NOT NULL, caller TEXT NOT NULL, branch TEXT NOT NULL, slot TEXT NOT NULL,
  root TEXT NOT NULL, key TEXT NOT NULL, offer TEXT NOT NULL,
  PRIMARY KEY (producer, caller, branch, slot)
);
CREATE INDEX IF NOT EXISTS capsule_observation_pin ON capsule_observations(producer, root, key);
"""


def _fact_table(rows):
    observation_words(rows)
    if len({row[0] for row in rows}) != len(rows):
        raise ValueError("duplicate capsule fact key")
    return sorted(rows, key=lambda row: row[0])


def _cut_at(store, version=None):
    if version is None:
        snapshot = store.one("SELECT snapshot FROM capsule_cuts ORDER BY rowid DESC LIMIT 1")
    else:
        snapshot = store.one("SELECT snapshot FROM capsule_cuts WHERE version=?", decimal_text(version))
    if snapshot is not None:
        snapshot.setdefault("charts", [])
        return snapshot
    if version in (None, 0):
        return {"version": 0, "facts": [], "grants": [], "pins": [], "charts": []}
    raise ValueError("unknown capsule cut version")


def cut(store, req):
    if set(req) == {"op"}:
        return _cut_at(store)
    if set(req) == {"op", "version"}:
        return _cut_at(store, nat(req["version"]))
    fields(req, ["op", "version", "facts", "grants"], ["pins", "charts"])
    previous = nat(req["version"])
    local = _fact_table(req["facts"])
    keys = {row[0] for row in local}
    pins = sequence(req.get("pins", []), "capsule pins")
    for pin in pins:
        fields(pin, ["key", "world", "root"])
        for value in pin.values():
            nat(value)
        if pin["key"] in keys:
            raise ValueError("capsule key has more than one authority at this cut")
        keys.add(pin["key"])
    grants = sorted({nat(g) for g in sequence(req["grants"], "capsule grants")})
    charts = validate_charts(req.get("charts", []))
    snapshot = {"version": previous + 1, "facts": local, "grants": grants, "charts": charts,
                "pins": sorted(pins, key=lambda pin: pin["key"])}
    latest = _cut_at(store)["version"]
    if previous < latest and _cut_at(store, previous + 1) == snapshot:
        return snapshot
    if previous != latest:
        raise ValueError("capsule cut has changed")
    store.db.execute("INSERT INTO capsule_cuts VALUES (?,?)", (decimal_text(previous + 1), dumps(snapshot)))
    return snapshot


def publish(store, root, facts):
    root_id = decimal_text(nat(root))
    content = {"kind": "capsule-replies", "facts": _fact_table(facts)}
    known = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if known is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root_id, dumps(content)))
    elif known != content:
        raise ValueError("immutable root already has different contents")
    return True


def _question(q):
    fields(q, ["caller", "branch", "slot", "archive", "world", "root", "key"])
    for field in ("caller", "branch", "slot", "world", "root", "key"):
        nat(q[field])
    if not isinstance(q["archive"], str) or re.fullmatch(r"[0-9a-f]{64}", q["archive"]) is None:
        raise ValueError("invalid capsule archive digest")


def _intent(caller, branch, slot):
    return dumps(["capsule", nat(caller), nat(branch), nat(slot)])


def recall(store, caller, branch, slot):
    return store.one("SELECT statement FROM answers WHERE intent=?", _intent(caller, branch, slot))


def answer(store, question):
    _question(question)
    if question["world"] != store.world:
        raise ValueError("capsule question addressed to another producer")
    intent = _intent(question["caller"], question["branch"], question["slot"])
    existing = store.one("SELECT statement FROM answers WHERE intent=?", intent)
    if existing is not None:
        if existing["question"] != question:
            raise ValueError("capsule slot already names a different question")
        return existing
    content = store.one("SELECT content FROM roots WHERE id=?", decimal_text(question["root"]))
    if content is None or content["kind"] != "capsule-replies":
        raise ValueError("unknown pinned capsule publication")
    row = next((row for row in content["facts"] if row[0] == question["key"]), None)
    if row is None:
        raise ValueError("capsule key absent from pinned publication")
    reply = {"question": question, "row": row}
    store.db.execute("INSERT INTO answers VALUES (?,?)", (intent, dumps(reply)))
    return reply


def _at_pin(store, pin):
    return store.one("SELECT offer FROM capsule_observations WHERE producer=? AND root=? AND key=? "
                     "ORDER BY rowid LIMIT 1", *(decimal_text(pin[k]) for k in ("world", "root", "key")))


def check_offer(store, reply):
    """Check historical issuance and any known slot or root without changing the cut."""
    fields(reply, ["question", "row"])
    q, row = reply["question"], reply["row"]
    _question(q)
    observation_words([row])
    if row[0] != q["key"]:
        raise ValueError("capsule answer does not match the requested key")
    if q["world"] == store.world and recall(store, q["caller"], q["branch"], q["slot"]) != reply:
        raise ValueError("capsule offer has no matching issuance at its producer")
    intent = tuple(decimal_text(q[k]) for k in ("world", "caller", "branch", "slot"))
    previous = store.one("SELECT offer FROM capsule_observations "
                         "WHERE producer=? AND caller=? AND branch=? AND slot=?", *intent)
    if previous is not None and previous != reply:
        raise ValueError("received conflicting offers for the same producer slot")
    pinned = _at_pin(store, q)
    if pinned is not None and pinned["row"] != row:
        raise ValueError("received conflicting observations at an immutable pin")
    return intent, previous


def admit(store, reply):
    """Remember an offer received from a trusted member or sealed archive."""
    intent, previous = check_offer(store, reply)
    if previous is not None:
        return previous
    q = reply["question"]
    store.db.execute("INSERT INTO capsule_observations VALUES (?,?,?,?,?,?,?)",
                     (*intent, decimal_text(q["root"]), decimal_text(q["key"]), dumps(reply)))
    return reply


def facts(store, cut):
    rows = list(cut["facts"])
    for pin in cut["pins"]:
        offer = _at_pin(store, pin)
        if offer is not None:
            rows.append(offer["row"])
    return sorted(rows, key=lambda row: row[0])


def evidence(store, cut, prefix):
    """Find a donor receipt for each consumed observation supplied by a pin."""
    observation_words(prefix)
    pins = {pin["key"]: pin for pin in cut["pins"]}
    offers = []
    for row in prefix:
        pin = pins.get(row[0])
        if pin is not None:
            offer = _at_pin(store, pin)
            if offer is not None and offer["row"] == row:
                offers.append(offer)
                del pins[row[0]]
    return offers
