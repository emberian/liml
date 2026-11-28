"""Bind a future-field certificate to the conversion and prefix of an open reply."""
from calculus.conversion import conversion_verdict
from calculus.hole_future import future_inputs, future_verdict
from calculus.notation import fields, nat, sequence
from calculus.requests import profile


def framed_future_packet(doc):
    if "archive" in doc:
        fields(doc, ["op", "archive"], ["facts"])
        archive = [nat(w) for w in sequence(doc["archive"], "archive")]
    else:
        fields(doc, ["op", "arity", "slots", "certificate", "field"], ["facts"])
        field = [nat(w) for w in sequence(doc["field"], "field")]
        kind, arity, slots, proof = future_inputs(doc)
        archive = [kind, arity, len(slots), *slots, len(proof), *proof, *field]
    facts = sequence(doc.get("facts", []), "facts")
    return [38, len(facts), *profile(facts), *archive]


def framed_future_verdict(packet, reply):
    if reply[:1] == [10]:
        cause = conversion_verdict({"op": "return-conversion"}, reply[1:])
        return dict(accepted=False, status="conversion-blocked", cause=cause,
                    archive=packet[2 + 3 * packet[1]:])
    return future_verdict(packet, reply)


def certified_field(archive):
    """Read the field suffix after opcode 38 has certified the archive's framing."""
    proof_size_at = 3 + archive[2]
    field_at = proof_size_at + 1 + archive[proof_size_at]
    return archive[field_at:]
