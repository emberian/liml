"""Conserved maintenance reservations in the trusted owner's serial journal.

The owner fixes a quote relation and reserves its ceiling. A Candle-checked
fill can reserve the right to publish before the owner's deadline. Regraft
consumes that right under the same SQLite lock as the account transfer.
"""
import json

from . import foliation_store as fs
from . import guarded_holes, language


SCHEMA = """
CREATE TABLE IF NOT EXISTS escrow_clock (
  singleton INTEGER PRIMARY KEY CHECK(singleton=1), genesis TEXT NOT NULL, now TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS escrow_accounts (actor TEXT PRIMARY KEY, balance TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS escrow_offers (key TEXT PRIMARY KEY, offer TEXT NOT NULL);
"""


def current_time(store):
    now = store.one("SELECT now FROM escrow_clock WHERE singleton=1")
    if now is None:
        raise ValueError("escrow genesis has not been installed")
    return now


def balance(store, actor):
    funds = store.one("SELECT balance FROM escrow_accounts WHERE actor=?", str(actor))
    if funds is None:
        raise ValueError("unknown escrow account")
    return funds


def set_balance(store, actor, funds):
    store.db.execute("UPDATE escrow_accounts SET balance=? WHERE actor=?", (str(funds), str(actor)))


def offer_at(store, key):
    return store.one("SELECT offer FROM escrow_offers WHERE key=?", str(key))


def update(store, offer):
    store.db.execute("UPDATE escrow_offers SET offer=? WHERE key=?", (json.dumps(offer), str(offer["key"])))


def genesis(store, req):
    if not isinstance(req["balances"], list):
        raise ValueError("expected initial account balances")
    rows = sorted(fs.numbers(row, 2) for row in req["balances"])
    if not rows or len(set(actor for actor, _ in rows)) != len(rows):
        raise ValueError("invalid initial escrow accounts")
    existing = store.one("SELECT genesis FROM escrow_clock WHERE singleton=1")
    if existing is not None:
        if existing != rows:
            raise ValueError("escrow genesis is immutable")
        return True
    store.db.execute("INSERT INTO escrow_clock VALUES (1,?,'0')", (json.dumps(rows),))
    store.db.executemany("INSERT INTO escrow_accounts VALUES (?,?)", ((str(a), str(n)) for a, n in rows))
    return True


def reserve(store, req):
    fields = ("key", "branch", "payer", "ceiling", "floor", "deadline", "history", "group", "anchor", "world", "root")
    terms = {k: fs.natural(req[k]) for k in fields}
    quotes = req["quotes"]
    if not isinstance(quotes, list) or not quotes:
        raise ValueError("expected a nonempty maintenance quote table")
    quotes = [{k: fs.natural(q[k]) for k in ("id", "payee", "amount")} for q in quotes]
    terms["quotes"] = sorted(quotes, key=lambda q: q["id"])
    if len(set(q["id"] for q in quotes)) != len(quotes):
        raise ValueError("duplicate quote id")
    payer, ceiling = terms["payer"], terms["ceiling"]
    for q in quotes:
        if q["payee"] == payer or not 0 < terms["floor"] <= q["amount"] <= ceiling:
            raise ValueError("quote outside escrow delegation")
        balance(store, q["payee"])
    key, branch = terms["key"], terms["branch"]
    previous = offer_at(store, key)
    if previous is not None:
        if not all(previous[k] == v for k, v in terms.items()):
            raise ValueError("escrow key already reserved on other terms")
        return previous
    now = current_time(store)
    if terms["deadline"] < now or terms["world"] == store.world:
        raise ValueError("invalid escrow deadline or witness provider")
    state = store.state(str(branch))
    proposal = state.get("proposal") or {}
    if proposal.get("key") == key and proposal.get("holes"):
        raise ValueError("issue escrow before the first witness request")
    origin = fs.history(store, terms["history"])
    if not any(e["id"] == terms["anchor"] and e["group"] == terms["group"] for e in origin["events"]):
        raise ValueError("escrow anchor is outside its origin group")
    epoch, _ = fs.grant(store, branch, key)
    if fs.refusal(store, branch, key, epoch, 0)[0] is not None:
        raise ValueError("escrow requires an active grant on a fresh target")
    funds = balance(store, payer)
    if funds < ceiling:
        raise ValueError("insufficient free funds for escrow")
    offer = dict(terms, epoch=epoch, status="open", accepted=None)
    store.db.execute("INSERT INTO escrow_offers VALUES (?,?)", (str(key), json.dumps(offer)))
    set_balance(store, payer, funds - ceiling)
    store.event(str(branch), op="escrow-reserved", key=key, ceiling=ceiling, epoch=epoch)
    return offer


def live_grant(store, offer):
    """Ask the worker whether the grant the offer was reserved under can still write its fresh target."""
    return fs.refusal(store, offer["branch"], offer["key"], offer["epoch"], 0)[0] is None


def candidate(store, branch, state, offer):
    """Return the checked receipt directly consumed by this owner's continuation."""
    proposal = state.get("proposal")
    if not proposal or proposal.get("outcome") is not None or state["pc"] >= len(state["program"]):
        return None
    source = state["program"][state["pc"]].get("regraft", {})
    value = source.get("value")
    if not isinstance(value, dict) or set(value) != {"witness"}:
        return None
    i = value["witness"]
    if type(i) is not int or i not in proposal.get("holes", []):
        return None
    # Two questions to the worker: is the reservation's grant still able to write a fresh
    # target, and would this proposal's own token and base version be admitted now.
    if (proposal["key"] != offer["key"] or int(branch) != offer["branch"] or not live_grant(store, offer)
            or fs.refusal(store, branch, offer["key"], proposal["token"][3], proposal["version"])[0] is not None):
        return None
    current = proposal["current"]
    if (proposal["historical"]["history"] != offer["history"] or current["group"] != offer["group"] or
            current["quantifier"] != "all" or not current["ready"]):
        return None
    hole = state["holes"][i]
    fill = hole.get("fill")
    if not fill or not any(q["id"] == fill["witness"] for q in offer["quotes"]):
        return None
    # The current projection must bind the same declaring anchor, provider and inventory.
    # address() reruns lexical source against the live proposal, including prior binders.
    addr = guarded_holes.address(store, branch, state, i)
    q = fill["question"]
    if (addr["world"], addr["root"], addr["claim"]["scope"][3]) != (offer["world"], offer["root"], offer["anchor"]):
        return None
    # Regraft consumes every hole opened in this proposal, even when the
    # selected quote uses only one. A stale sibling cannot lock up a refund.
    reads = language.witness_reads_at(state["program"], state["pc"])
    required = guarded_holes.dependencies(state, set(reads).union(proposal["holes"]))
    for index in required:
        live = addr if index == i else guarded_holes.address(store, branch, state, index)
        if not guarded_holes.usable(store, state["holes"][index], live):
            return None
    receipt = dict(witness=fill["witness"], hole=i, slot=q["slot"], proof=fill["event_sha256"], claim=addr["claim"])
    other = [index for index in required if index != i]
    if other:
        receipt["dependencies"] = guarded_holes.citations(state, other)
    return receipt


def observe(store, branch, state):
    """Latch a timely, fully checked right in the transaction that saves the fill."""
    proposal = state.get("proposal")
    if not proposal or proposal.get("outcome") is not None or not proposal.get("holes"):
        return
    offer = offer_at(store, proposal["key"])
    if not offer or offer["status"] != "open":
        return
    now = current_time(store)
    if now > offer["deadline"]:
        return
    receipt = candidate(store, branch, state, offer)
    if receipt is not None and (offer["accepted"] or {}).get("receipt") != receipt:
        offer["accepted"] = {"at": now, "receipt": receipt}
        update(store, offer)
        store.event(branch, op="escrow-accepted", key=offer["key"], at=now, proof=receipt["proof"], witness=receipt["witness"])


def accepted_now(store, branch, state, offer):
    accepted = offer["accepted"]
    return accepted is not None and candidate(store, branch, state, offer) == accepted["receipt"]


def settle(store, branch, state, target):
    """Carry out the transfer or give the refusal reason, before regraft writes the target."""
    offer = offer_at(store, target["key"])
    if offer is None:
        return None
    if offer["status"] != "open":
        return "escrow-closed"
    if not accepted_now(store, branch, state, offer):
        return "escrow-expired" if current_time(store) > offer["deadline"] else "escrow-witness"
    accepted = offer["accepted"]
    receipt = accepted["receipt"]
    if receipt["witness"] != target["value"]:
        return "escrow-witness"
    quote = next(q for q in offer["quotes"] if q["id"] == receipt["witness"])
    payee, amount = quote["payee"], quote["amount"]
    refund = offer["ceiling"] - amount
    set_balance(store, payee, balance(store, payee) + amount)
    set_balance(store, offer["payer"], balance(store, offer["payer"]) + refund)
    payment = dict(receipt, payee=payee, amount=amount, refund=refund, accepted_at=accepted["at"], settled_at=current_time(store))
    offer.update(status="paid", payment=payment)
    update(store, offer)
    target["escrow"] = payment
    return None


def release(store, req):
    offer = offer_at(store, fs.natural(req["key"]))
    if offer is None:
        raise ValueError("unknown escrow reservation")
    if offer["status"] != "open":
        return offer
    now = current_time(store)
    if live_grant(store, offer):
        if now <= offer["deadline"]:
            raise ValueError("live escrow reservation")
        branch = str(offer["branch"])
        if accepted_now(store, branch, store.state(branch), offer):
            raise ValueError("timely accepted escrow proof is awaiting publication")
        reason = "expired"
    else:
        reason = "revoked"
    payer = offer["payer"]
    set_balance(store, payer, balance(store, payer) + offer["ceiling"])
    offer.update(status="refunded", released_at=now, reason=reason)
    update(store, offer)
    store.event(str(offer["branch"]), op="escrow-refunded", key=offer["key"], reason=reason, at=now)
    return offer


def ledger(store):
    now = current_time(store)
    balances = sorted([int(a), int(b)] for a, b in store.db.execute("SELECT actor,balance FROM escrow_accounts"))
    offers = sorted((json.loads(row[0]) for row in store.db.execute("SELECT offer FROM escrow_offers")), key=lambda offer: offer["key"])
    held = sum(offer["ceiling"] for offer in offers if offer["status"] == "open")
    return dict(now=now, balances=balances, offers=offers, held=held, total=held + sum(b for _, b in balances))


def dispatch(store, req):
    op = req["op"]
    if op == "escrow-genesis":
        return genesis(store, req)
    if op == "escrow-reserve":
        return reserve(store, req)
    if op == "escrow-release":
        return release(store, req)
    if op == "escrow-ledger":
        return ledger(store)
    if op == "escrow-clock":
        now = fs.natural(req["now"])
        if now < current_time(store):
            raise ValueError("escrow owner clock cannot rewind")
        store.db.execute("UPDATE escrow_clock SET now=? WHERE singleton=1", (str(now),))
        return now
    raise ValueError("unknown escrow operation")
