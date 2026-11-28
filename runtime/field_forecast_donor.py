"""Immutable forecast publications and addressed proof offers between trusted vats."""

from calculus.check import check
from calculus.framed_future import framed_future_packet
from calculus.hole_future import _event as event_words
from calculus.notation import fields, nat, sequence
from calculus.requests import term
from . import json_words
from .capsule_store import packed
from .language import decimal_text


def _words(value, name):
    return [nat(w) for w in sequence(value, name)]


def _slots(slots):
    return [w for t in reversed(sequence(slots, "slots")) for w in term(t)]


def _parts(archive):
    """Split a length-framed candidate before trusting any donor-supplied offset."""
    words = _words(archive, "forecast archive")
    if len(words) < 4 or words[0] not in (0, 1):
        raise ValueError("invalid framed forecast header")
    end_slots = 3 + words[2]
    if end_slots >= len(words):
        raise ValueError("truncated forecast slot table")
    field_at = end_slots + 1 + words[end_slots]
    if field_at >= len(words):
        raise ValueError("forecast archive lacks its complete proof or field checkpoint")
    return ("separator", "uniform")[words[0]], words[1], words[3:end_slots], words[field_at:]


def _intent(caller, branch, slot):
    return json_words.dumps(["field-forecast", nat(caller), nat(branch), nat(slot)])


def recall(store, caller, branch, slot):
    return store.one("SELECT statement FROM answers WHERE intent=?", _intent(caller, branch, slot))


def _subject(question):
    fields(question, ["caller", "branch", "slot", "world", "root", "revision", "field",
                      "arity", "slots", "event"])
    for key in ("caller", "branch", "slot", "world", "root", "revision"):
        nat(question[key])
    event_words(question["event"])
    field = _words(question["field"], "field checkpoint")
    if not field:
        raise ValueError("forecast requires an open field checkpoint")
    return nat(question["arity"]), _slots(question["slots"]), field


def publish(store, req):
    """Compile the immutable proof template. Its cut and open run are supplied on use."""
    fields(req, ["op", "root", "arity", "slots", "event", "certificate"], ["field"])
    root = decimal_text(nat(req["root"]))
    event_words(req["event"])
    authored = dict(op="verify-framed-future", field=[], arity=req["arity"], slots=req["slots"],
                    certificate=req["certificate"])
    # No fact triples were submitted. Strip the opcode and count, leaving the
    # canonical framed header and proof. The whole run archive follows them.
    template = framed_future_packet(authored)[2:]
    if template[0] != 1:
        raise ValueError("a field forecast requires a uniform certificate")
    pin = _words(req["field"], "pinned field checkpoint") if "field" in req else None
    if pin == []:
        raise ValueError("an exact field pin must contain a checkpoint")
    content = dict(kind="field-forecast", template=template, event=req["event"], field=pin)
    previous = store.one("SELECT content FROM roots WHERE id=?", root)
    if previous is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, packed(content)))
    elif packed(previous) != packed(content):
        raise ValueError("immutable root already has different contents")
    return True


def _published_archive(store, question, arity, slots, field):
    root = decimal_text(question["root"])
    content = store.one("SELECT content FROM roots WHERE id=?", root)
    if content is None or content["kind"] != "field-forecast":
        raise ValueError("unknown pinned field forecast")
    template = content["template"]
    header = [1, arity, len(slots), *slots]
    applies = (template[:len(header)] == header and content["event"] == question["event"]
               and (content["field"] is None or content["field"] == field))
    return template + field if applies else None


def answer(store, question):
    """Issue a stable proof offer. The requesting vat supplies the evidence for its own run."""
    arity, slots, field = _subject(question)
    if question["world"] != store.world:
        raise ValueError("forecast question addressed to another vat")
    intent = _intent(question["caller"], question["branch"], question["slot"])
    previous = recall(store, question["caller"], question["branch"], question["slot"])
    if previous is not None:
        if packed(previous["question"]) != packed(question):
            raise ValueError("forecast slot already names another question")
        return previous
    reply = dict(question=question, archive=_published_archive(store, question, arity, slots, field))
    store.db.execute("INSERT INTO answers VALUES (?,?)", (intent, packed(reply)))
    return reply


def recheck(store, expected, reply, facts):
    """Check a delivered proof against the owner's stored question and receiving cut."""
    arity, slots, field = _subject(expected)
    fields(reply, ["question", "archive"])
    if packed(reply["question"]) != packed(expected):
        raise ValueError("forecast reply addresses a different question")
    archive = reply["archive"]
    if archive is None:
        return dict(accepted=False, status="no-offer")
    if _parts(archive) != ("uniform", arity, slots, field):
        return dict(accepted=False, status="forecast-mismatch")
    return _verdict(store, expected["event"], archive, facts)


def _verdict(store, event, archive, facts):
    verdict = check(dict(op="verify-framed-future", archive=archive, facts=facts), kernel=store.kernel)
    if not verdict["accepted"]:
        return verdict
    descriptor = verdict["descriptor"]
    if descriptor is None or descriptor["event"] != event:
        return dict(verdict, accepted=False, status="prediction-mismatch")
    if descriptor["unpaid"]:
        return dict(verdict, accepted=False, status="prediction-unpaid")
    return verdict


def portable_offer(guard):
    """Keep the original addressed proof when a sealed guard has received one."""
    if guard is None:
        return None
    offer = guard.get("carried") or guard.get("reply")
    return offer if offer is not None and offer["archive"] is not None else None


def _recorded_delivery(store, original, offer):
    # Field events are indexed by branch. Decode with the same unbounded
    # natural-number reader used for the archived question and proof.
    events = store.db.execute("SELECT event FROM journal WHERE branch=? ORDER BY sequence DESC",
                              (decimal_text(original["branch"]),))
    expected = packed(offer)
    found = False
    for (text,) in events:
        event = json_words.loads(text)
        if event["op"] == "deliver-field-forecast" and event["revision"] == original["revision"]:
            if found or packed(event["reply"]) != expected:
                return False
            found = True
    return found


def bind_carried(store, question, offer):
    """Check a source receipt supplied by an authenticated exact-field handoff.

    The caller establishes the sealed source-image pin and the receiving chart.
    The original caller and branch remain the addresses recorded by the donor.
    """
    fields(offer, ["question", "archive"])
    original = offer["question"]
    subject = _subject(question)
    if _subject(original) != subject or any(original[k] != question[k] for k in
            ("world", "root", "revision", "slot", "event")):
        raise ValueError("carried forecast differs from the checkpoint or experiment")
    arity, slots, field = subject
    revision = question["revision"]
    if len(field) < 2 or field[1] != revision or question["slot"] != revision:
        raise ValueError("carried forecast does not identify its field revision")
    if offer["archive"] is None or _parts(offer["archive"]) != ("uniform", arity, slots, field):
        raise ValueError("carried forecast lacks a uniform proof for this exact subject")
    if original["world"] == store.world:
        issued = recall(store, original["caller"], original["branch"], original["slot"])
        if packed(issued) != packed(offer):
            raise ValueError("carried forecast differs from the donor's original issue")
        if _published_archive(store, original, arity, slots, field) != offer["archive"]:
            raise ValueError("carried forecast differs from the donor's immutable publication")
    if original["caller"] == store.world and not _recorded_delivery(store, original, offer):
        raise ValueError("carried forecast has no matching delivery in its original caller's journal")
    return offer


def recheck_carried(store, question, offer, facts):
    """Re-execute the original proof bytes at the receiving cut after checking their origin."""
    carried = bind_carried(store, question, offer)
    return _verdict(store, question["event"], carried["archive"], facts)
