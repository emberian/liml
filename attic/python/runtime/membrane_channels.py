"""Sequence immutable method tables and issue addressed observations to durable subscribers."""

from calculus.notation import fields, nat, sequence
from . import json_words
from .language import decimal_integer, decimal_text


# Each caller allocates an ordinary answer ticket for each observed generation.
# A missing table entry uses that ticket too. Guard the two older insertion
# paths at commit, including a witness search started before the channel read.
SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_channel_heads (
  channel TEXT PRIMARY KEY, generation TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS membrane_channel_publications (
  channel TEXT NOT NULL, generation TEXT NOT NULL, root TEXT NOT NULL,
  PRIMARY KEY(channel,generation)
);
CREATE TABLE IF NOT EXISTS membrane_channel_subscriptions (
  subscriber TEXT PRIMARY KEY, question TEXT NOT NULL, issued TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS membrane_channel_seeds (
  subscriber TEXT PRIMARY KEY, offer TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS membrane_channel_deliveries (
  subscriber TEXT NOT NULL, generation TEXT NOT NULL, intent TEXT NOT NULL UNIQUE, reply TEXT NOT NULL,
  PRIMARY KEY(subscriber,generation)
);
CREATE TRIGGER IF NOT EXISTS membrane_channel_ordinary_ticket BEFORE INSERT ON answers
WHEN EXISTS (SELECT 1 FROM membrane_channel_deliveries WHERE intent=NEW.intent)
BEGIN SELECT RAISE(ABORT, 'ordinary ticket already issued to a channel generation'); END;
CREATE TRIGGER IF NOT EXISTS membrane_channel_witness_ticket BEFORE INSERT ON witness_answers
WHEN EXISTS (SELECT 1 FROM membrane_channel_deliveries
             WHERE intent='[' || NEW.caller || ',' || NEW.branch || ',' || NEW.slot || ']')
BEGIN SELECT RAISE(ABORT, 'witness ticket already issued to a channel generation'); END;
"""


def _root(store, channel, generation):
    row = store.db.execute("SELECT root FROM membrane_channel_publications WHERE channel=? AND generation=?",
                           (channel, decimal_text(generation))).fetchone()
    return decimal_integer(row[0]) if row else None


def publish(store, req):
    fields(req, ["op", "channel", "expected", "root"])
    channel, expected, root = (nat(req[k]) for k in ("channel", "expected", "root"))
    key = decimal_text(channel)
    generation = expected + 1
    previous = _root(store, key, generation)
    receipt = dict(status="published", world=store.world, channel=channel, generation=generation, root=root)
    if previous is not None:
        if previous != root:
            raise ValueError("channel generation already pins a different root")
        return dict(receipt, duplicate=True)
    head = store.db.execute("SELECT generation FROM membrane_channel_heads WHERE channel=?", (key,)).fetchone()
    if expected != (decimal_integer(head[0]) if head else 0):
        raise ValueError("channel publication does not follow its current generation")
    table = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if table is None or table["kind"] != "table":
        raise ValueError("a channel generation requires a published method table")
    store.db.execute("INSERT INTO membrane_channel_publications VALUES (?,?,?)",
                     (key, decimal_text(generation), decimal_text(root)))
    store.db.execute("INSERT OR REPLACE INTO membrane_channel_heads VALUES (?,?)", (key, decimal_text(generation)))
    return dict(receipt, duplicate=False)


def _question(raw):
    keys = ("caller", "branch", "slot", "world", "channel", "method", "arg")
    fields(raw, keys)
    return {k: nat(raw[k]) for k in keys}


def _subscription(store, raw):
    q = _question(raw)
    if q["world"] != store.world:
        raise ValueError("channel subscription addresses another vat")
    subscriber = json_words.dumps([q["caller"], q["branch"], q["slot"]])
    row = store.db.execute("SELECT question,issued FROM membrane_channel_subscriptions WHERE subscriber=?",
                           (subscriber,)).fetchone()
    if row and json_words.loads(row[0]) != q:
        raise ValueError("subscription slot already pins a different channel or selector")
    return q, subscriber, decimal_integer(row[1]) if row else None


def _delivery(store, subscriber, generation):
    return store.one("SELECT reply FROM membrane_channel_deliveries WHERE subscriber=? AND generation=?",
                     subscriber, decimal_text(generation))


def verify_offer(store, offer):
    """Validate the issued observation, checking this vat's own claims against its ledger."""
    fields(offer, ("status", "question", "generation", "ticket", "root", "row"))
    q = _question(offer["question"])
    generation, ticket, root = (nat(offer[k]) for k in ("generation", "ticket", "root"))
    if generation == 0:
        raise ValueError("a channel observation must name an issued generation")
    if offer["status"] == "present":
        row = [nat(word) for word in sequence(offer["row"], "channel observation", 8)]
        address = [q["caller"], q["branch"], ticket, q["world"], root, q["method"], q["arg"]]
        if not store.kernel.admits(address, row):
            raise ValueError("channel observation failed addressed admission")
    elif offer["status"] != "absent" or offer["row"] is not None:
        raise ValueError("expected a present or absent issued channel observation")
    if store.world == q["world"]:
        _, subscriber, _ = _subscription(store, q)
        if _delivery(store, subscriber, generation) != offer:
            raise ValueError("channel observation differs from its issuer record")
    return offer


def read(store, req):
    fields(req, ["op", "question", "after", "ticket"], ["predecessor"])
    q, subscriber, issued = _subscription(store, req["question"])
    after, ticket = nat(req["after"]), nat(req["ticket"])
    seed = store.one("SELECT offer FROM membrane_channel_seeds WHERE subscriber=?", subscriber)
    if "predecessor" in req:
        original = verify_offer(store, req["predecessor"])
        if any(q[k] != original["question"][k] for k in ("world", "channel", "method", "arg")):
            raise ValueError("carried cursor addresses a different channel or selector")
        if issued is None:
            if original["generation"] != after:
                raise ValueError("predecessor must attest to the starting generation")
            seed = original
        elif original != seed:
            raise ValueError("subscription already pins its original predecessor")
    start = seed["generation"] if seed else 0
    if after < start or after > (start if issued is None else issued):
        raise ValueError("cannot skip or rewind beyond this subscription's issued generations")
    if issued is None:
        store.db.execute("INSERT INTO membrane_channel_subscriptions VALUES (?,?,?)",
                         (subscriber, json_words.dumps(q), decimal_text(start)))
        if seed:
            store.db.execute("INSERT INTO membrane_channel_seeds VALUES (?,?)",
                             (subscriber, json_words.dumps(seed)))
    generation = after + 1
    if issued is not None and after < issued:
        prior = _delivery(store, subscriber, generation)
        if prior["ticket"] != ticket:
            raise ValueError("a channel retry must name the ticket used for that generation")
        return prior

    root = _root(store, decimal_text(q["channel"]), generation)
    if root is None:
        return dict(status="caught-up", question=q, generation=after, ticket=ticket, root=None, row=None)

    identity = [q["caller"], q["branch"], ticket]
    intent = json_words.dumps(identity)
    witness = store.db.execute("SELECT 1 FROM witness_answers WHERE caller=? AND branch=? AND slot=?",
                               [decimal_text(n) for n in identity]).fetchone()
    used = store.db.execute("SELECT 1 FROM answers WHERE intent=? UNION ALL "
                            "SELECT 1 FROM membrane_channel_deliveries WHERE intent=?", (intent, intent)).fetchone()
    if witness or used:
        raise ValueError("channel generation requires a fresh addressed ticket")
    table = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    present = any(m == q["method"] and a == q["arg"] for m, a, _ in table["entries"])
    row = store.answer([*identity, store.world, root, q["method"], q["arg"]]) if present else None
    reply = dict(status="present" if present else "absent", question=q, generation=generation,
                 ticket=ticket, root=root, row=row)
    store.db.execute("INSERT INTO membrane_channel_deliveries VALUES (?,?,?,?)",
                     (subscriber, decimal_text(generation), intent, json_words.dumps(reply)))
    store.db.execute("UPDATE membrane_channel_subscriptions SET issued=? WHERE subscriber=?",
                     (decimal_text(generation), subscriber))
    return reply


def handle(store, req):
    """All mutations share the enclosing Store.turn transaction."""
    if req["op"] == "publish-channel":
        return publish(store, req)
    if req["op"] == "read-channel":
        return read(store, req)
    if req["op"] == "recall-channel":
        fields(req, ["op", "question", "generation"])
        _, subscriber, _ = _subscription(store, req["question"])
        return _delivery(store, subscriber, nat(req["generation"]))
    raise ValueError("unknown channel operation")
