"""Editable judgments for suspending key conversion and returning a live request."""
from calculus.notation import fields, nat, sequence
from calculus.requests import (case_pairs, growth_branch, growth_packet, profile,
                               selection, ticket_receipt)

FRAME_OPS = frozenset(("capture-conversion", "resume-conversion", "issue-conversion", "return-conversion"))


def conversion_packet(doc):
    op = doc["op"]
    if op == "capture-conversion":
        fields(doc, ["op", "count", "request"], ["facts"])
        request = doc["request"]
        if not isinstance(request, dict) or request.get("op") != "grow-request":
            raise ValueError("capture requires a grow-request judgment")
        if "facts" in doc and "facts" in request:
            raise ValueError("supply the capture facts once")
        facts = doc.get("facts", request.get("facts", []))
        return [28, 0, nat(doc["count"]), *growth_packet(request, facts, profile(facts))[1:]]

    returning = op == "return-conversion"
    fields(doc, ["op", "issued", "reply"] if returning else ["op", "frame"],
           ["facts"] if returning else ["facts", "select", "extension"])
    facts = doc.get("facts", [])
    cut = [len(sequence(facts, "facts")), *profile(facts)]
    frame = [nat(n) for n in sequence(doc["issued" if returning else "frame"], "frame")]
    if returning:
        return [29, 2, nat(doc["reply"]), *cut, *frame]

    opcode, action = (29, 0) if op == "issue-conversion" else (28, 1)
    if "select" not in doc and "extension" not in doc:
        return [opcode, action, *cut, *frame]
    if "select" not in doc:
        raise ValueError("an extension must select an old or fresh case, or select null for a family plan")
    selected = doc["select"]
    mode, case = (0, 0) if selected is None else selection(selected)
    delta = fields(doc.get("extension", {}), [], ["fresh", "donors", "seams", "schedule"])
    schedule = delta.get("schedule", "exact")
    if schedule not in ("exact", "exchange"):
        raise ValueError("schedule must be 'exact' or 'exchange'")
    fresh = [nat(n) for n in sequence(delta.get("fresh", []), "fresh")]
    rows = [growth_branch(row, schedule) for row in sequence(delta.get("donors", []), "donors")]
    seams = case_pairs(delta.get("seams", []), "seams")
    return [opcode, action + 1, mode, case, len(fresh), len(rows), len(seams), cut[0], *fresh,
            *(w for row in rows for w in row), *(w for seam in seams for w in seam), *cut[1:], *frame]


def frame_result_type(frame):
    """Display the source result family from an already kernel-admitted frame."""
    pos = 2 + frame[1]
    _, _, n_old, n_fresh, n_donors, n_seams = frame[pos:pos + 6]
    pos += 6
    for count, following in ((n_old, n_fresh), (n_donors, 2 * n_seams)):
        for _ in range(count):
            _, n_clock, n_body = frame[pos:pos + 3]
            pos += 3 + n_clock + n_body
        pos += following
    n_facts, n_vars, _, n_pre, n_post, _, _ = frame[pos:pos + 7]
    pos += 7 + 3 * n_facts + n_vars + n_pre + n_post
    # Two postfix key expressions precede the result type. Both expressions
    # remain on the stack when its separate type constructor is reached.
    stack = []
    while pos < len(frame):
        tag = frame[pos]
        pos += 1
        if tag in (0, 1):
            stack.append({"var" if tag == 0 else "lit": frame[pos]})
            pos += 1
        elif tag == 4:
            stack.append({"known": frame[pos:pos + 3]})
            pos += 3
        elif tag == 6:
            stack.append("Nat")
        else:
            name, arity = {2: ("add", 2), 3: ("let", 2), 5: ("seal", 3), 7: ("ground", 2)}[tag]
            stack[-arity:] = [{name: stack[-arity:]}]
    return stack[-1]


def conversion_verdict(doc, reply):
    op = doc["op"]
    if reply == [2]:
        return dict(status="malformed", accepted=False)
    if reply == [0]:
        return dict(status="refused", accepted=False)
    if reply[:1] == [3] and len(reply) > 1:
        return dict(status="awaiting", accepted=False, missing=reply[1:])
    if reply[:1] == [4] and len(reply) == 3:
        return dict(status="conflict", accepted=False, seam=reply[1:])
    if reply[:1] == [6] and len(reply) >= 2 and len(reply) == 2 + 3 * reply[1]:
        return dict(status="missing-facts", accepted=False,
                    missing_facts=[reply[i:i + 3] for i in range(2, len(reply), 3)])
    if op == "capture-conversion" and reply[:1] == [5] and len(reply) >= 3:
        frame = reply[1:]
        count, n_witness = frame[:2]
        if count == n_witness and len(frame) > 2 + n_witness:
            return dict(status="captured", accepted=True, count=count,
                        checked=frame[2:2 + count], frame=frame, type=frame_result_type(frame))
    if op == "issue-conversion" and reply[:1] == [7] and len(reply) >= 3:
        issued = reply[1:]
        count, n_witness = issued[:2]
        offer = issued[2 + count:2 + n_witness]
        if len(offer) == 6 and n_witness == count + 6:
            key, src, dst, clock, old_warrant, new_warrant = offer
            return dict(status="issued", accepted=True, issued=issued, offer=offer, key=key,
                        source_port=src, port=dst, clock_code=clock, source_warrant=old_warrant,
                        warrant=new_warrant, type=frame_result_type(issued))
    if op == "resume-conversion" and reply == [1]:
        return dict(status="ready", accepted=True)
    if op in ("resume-conversion", "return-conversion") and len(reply) == 10 and reply[0] == 1:
        frame = doc["frame"] if op == "resume-conversion" else doc["issued"]
        return dict(status="returned", accepted=True, **ticket_receipt(reply, frame_result_type(frame)))
    raise RuntimeError("unexpected conversion frame result; build the current worker")
