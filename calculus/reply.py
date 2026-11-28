"""Source and receipts for dependent fields appended to an issued conversion."""
from calculus.conversion import conversion_verdict, frame_result_type
from calculus.notation import fields, nat, sequence
from calculus.requests import profile, term, ticket_receipt, ty


def encode_schema(schema):
    rows = []

    def visit(node):
        if not isinstance(node, dict) or len(node) != 1:
            raise ValueError("expected a reply schema constructor")
        tag, args = next(iter(node.items()))
        if tag == "return":
            fields(args, ["type", "term"])
            rows.append([0, *ty(args["type"]), *term(args["term"])])
        elif tag == "read":
            fields(args, ["type", "then"])
            visit(args["then"])
            rows.append([1, *ty(args["type"])])
        elif tag == "if":
            fields(args, ["equal", "then", "else"])
            left, right = sequence(args["equal"], "equal", 2)
            visit(args["then"])
            visit(args["else"])
            rows.append([2, *term(left), *term(right)])
        else:
            raise ValueError(f"unknown reply schema constructor {tag!r}")

    visit(schema)
    return [len(rows), *(word for row in rows for word in (len(row), *row))]


def field_packet(doc):
    if "archive" in doc:
        fields(doc, ["op", "archive"], ["facts", "extra"])
        archive = [nat(x) for x in sequence(doc["archive"], "archive")]
    else:
        fields(doc, ["op", "issued", "reply", "schema"], ["facts", "extra"])
        issued = [nat(x) for x in sequence(doc["issued"], "issued")]
        archive = [nat(doc["reply"]), 0, *encode_schema(doc["schema"]), *issued]
    facts = sequence(doc.get("facts", []), "facts")
    extra = [nat(x) for x in sequence(doc.get("extra", []), "extra")]
    return [32, len(facts), len(extra), *profile(facts), *extra, *archive]


def archive_parts(archive):
    """Locate the prefix and original flight in a kernel-admitted archive."""
    end = 2 + archive[1]
    pos = end + 1
    for _ in range(archive[end]):
        pos += 1 + archive[pos]
    return archive[2:end], archive[pos:]


def field_verdict(doc, reply):
    if reply[:1] == [10]:
        reason = conversion_verdict({"op": "return-conversion"}, reply[1:])
        return dict(status="conversion-blocked", accepted=False, cause=reason)
    if reply[:1] in ([0], [2], [6]):
        return conversion_verdict({"op": "return-conversion"}, reply)
    if len(reply) < 13 or reply[0] not in (8, 9) or reply[1] != 1:
        raise RuntimeError("unexpected dependent field result; build the current worker")
    receipt_words = reply[1:11]
    if reply[11] == 0:
        end, address = 12, ["nat"]
    elif reply[11] == 1 and len(reply) >= 15:
        end, address = 14, ["ground", *reply[12:14]]
    else:
        raise RuntimeError("invalid dependent field address from the worker")
    if reply[0] == 8:
        archive = reply[end:]
        consumed, issued = archive_parts(archive)
        outcome = dict(status="awaiting-field", archive=archive, received_fields=consumed)
    else:
        if len(reply) != end + 1:
            raise RuntimeError("trailing or missing words on a typed reply")
        past, issued = archive_parts(doc["archive"]) if "archive" in doc else ([], doc["issued"])
        outcome = dict(status="returned", value=reply[end], received_fields=past + doc.get("extra", []))
    return dict(outcome, accepted=True, address=address,
                receipt=ticket_receipt(receipt_words, frame_result_type(issued)))
