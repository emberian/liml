"""Receiver-owned Ground rights and addressed Candle payments for generative offers."""
from candle import common
from calculus.notation import fields, nat, sequence
from . import hole_provider, scoped_ground, scoped_store
from .capsule_store import digest, packed
from .language import decimal_text
from .vat import Refused


# Candle scope words are 64-bit naturals. The digest covers the complete offer,
# the receiving selection, the physical fact, the pinned rule and owner ticket.
_SCOPE = [int.from_bytes(b"GENF", "big"), 1]


def _policy(store, owner):
    if not isinstance(owner, dict) or owner.get("format") != "scoped-ticket/1":
        raise Refused("expected a scoped owner ticket")
    branch = decimal_text(nat(owner.get("branch")))
    state = store.state(branch)
    if state.get("kind") != "scoped" or packed(owner) != packed(scoped_store.ticket(store, branch, state)):
        raise Refused("the generative fact owner has changed cut")
    return state["live_policy"]


def standing_facts(store, owner):
    """Scoped grounds whose root denotes a physical generative port."""
    return [list(row) for row in _policy(store, owner).get("grounds", []) if row[0] in (0, 1)]


def _fact(triple):
    port, key, value = map(nat, sequence(triple, "physical fact", 3))
    if port > 1:
        raise Refused("generative physical facts use port 0 or 1")
    return [port, key, value]


def _rule(store, owner, fact):
    rule = scoped_ground.rule_for(_policy(store, owner), fact[:2])
    if (rule is None or "strategy" in rule or "row_maps" in rule
            or rule["provider"]["world"] == store.world or not rule["cases"]
            or not all(fact[2] in choices for _, choices in rule["cases"])):
        return None
    return rule


def allowed(store, owner, triple, donor_world, donor_root):
    """The current owner must name this donor and admit the physical witness in every case."""
    provider = {"world": nat(donor_world), "root": nat(donor_root)}
    rule = _rule(store, owner, _fact(triple))
    return rule is not None and rule["provider"] == provider


def _slot(body):
    # The donor already journals (caller, branch, slot). Repeated requests here
    # have that same durable address regardless of the order of other payments.
    return int(digest(["generative-ground-slot/1", body]), 16)


def make_question(store, owner, offer, selection, triple):
    fact = _fact(triple)
    rule = _rule(store, owner, fact)
    if rule is None:
        raise Refused("the current owner has no direct donor grant for this physical fact")
    offer = [nat(n) for n in sequence(offer, "issued generative offer")]
    if not offer or offer[0] != 1:
        raise Refused("expected an issued generative offer")
    fields(selection, ["world", "branch", "generation", "publication", "origin", "reply"])
    if nat(selection["world"]) != store.world:
        raise Refused("the selected generative branch belongs to another receiving vat")
    branch = nat(selection["branch"])
    for name in ("generation", "publication", "reply"):
        nat(selection[name])
    binding = ["generative-ground/1", owner, offer, selection, fact, rule]
    scope = [*_SCOPE, *scoped_ground._digest_words(binding)]
    claim = {"scope": scope, "cases": rule["cases"]}
    common.validate_claim(**claim)
    body = {"caller": store.world, "branch": branch, **rule["provider"],
            "fact": fact, "candidate": fact[2], "claim": claim}
    return {**body, "slot": _slot(body)}


def _donor_question(store, question):
    fields(question, ["caller", "branch", "slot", "world", "root", "fact", "candidate", "claim"])
    if nat(question["world"]) != store.world or nat(question["caller"]) == store.world:
        raise Refused("generative witness question addresses a different donor")
    fact = _fact(question["fact"])
    claim = fields(question["claim"], ["scope", "cases"])
    common.validate_claim(**claim)
    if (len(claim["scope"]) != len(_SCOPE) + 4 or claim["scope"][:len(_SCOPE)] != _SCOPE
            or nat(question["candidate"]) != fact[2]):
        raise Refused("generative question has a different scope or candidate")
    if nat(question["slot"]) != _slot({k: v for k, v in question.items() if k != "slot"}):
        raise Refused("generative question does not match its addressed slot")
    nat(question["root"])
    nat(question["branch"])
    return {k: v for k, v in question.items() if k != "fact"}


def answer(store, question):
    """Only the addressed donor opens its pinned inventory and journals this exact reply."""
    wire = _donor_question(store, question)
    return dict(hole_provider.answer(store, wire), question=question)


def recall(store, question):
    wire = _donor_question(store, question)
    reply = hole_provider.recall(store, wire["caller"], wire["branch"], wire["slot"])
    if reply is None:
        return None
    if packed(reply["question"]) != packed(wire):
        raise Refused("the donor slot holds a different witness question")
    return dict(reply, question=question)


def realize(store, owner, offer, selection, triple, reply):
    """Replay the privately recalled response against the receiver's current question."""
    fields(reply, ["question", "witness", "proof"])
    question = make_question(store, owner, offer, selection, triple)
    if packed(reply["question"]) != packed(question):
        raise Refused("the witness receipt belongs to a different generative question")
    if reply["witness"] is None:
        raise Refused("the addressed donor did not supply the requested witness")
    if nat(reply["witness"]) != question["candidate"]:
        raise Refused("the named witness differs from the selected physical fact")
    proof = reply["proof"]
    if not isinstance(proof, dict) or proof.get("profile") != common.PROFILE:
        raise Refused("the direct generative rule requires a Candle membership proof")
    event = common.verify(**question["claim"], witness=reply["witness"], certificate=proof)
    _policy(store, owner)
    return {"fact": question["fact"], "question": question, "witness": reply["witness"],
            "proof": proof, "event_sha256": event}


def recheck(store, owner, offer, selection, receipt):
    fields(receipt, ["fact", "question", "witness", "proof", "event_sha256"])
    reply = {k: receipt[k] for k in ("question", "witness", "proof")}
    verified = realize(store, owner, offer, selection, receipt["fact"], reply)
    if packed(verified) != packed(receipt):
        raise Refused("the generative payment records a different Candle theorem")
    return verified["fact"]
