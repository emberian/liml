"""Source and receipts for dependent fields appended to an issued conversion."""
from calculus.conversion import conversion_verdict, frame_result_type
from calculus.notation import fields, nat, sequence
from calculus.requests import profile, term, ticket_receipt, ty


def scoped(node, names):
    """Resolve a name at its binder, including the anonymous binder in a let body."""
    if isinstance(node, list):
        return [scoped(child, names) for child in node]
    if not isinstance(node, dict):
        return node
    if set(node) == {"var"} and isinstance(node["var"], str):
        name = node["var"]
        if name not in names:
            raise ValueError(f"unbound reply variable {name!r}")
        return {"var": names.index(name)}
    if set(node) == {"let"}:
        value, body = sequence(node["let"], "let", 2)
        return {"let": [scoped(value, names), scoped(body, (None, *names))]}
    return {tag: scoped(arg, names) for tag, arg in node.items()}


def encode_schema(schema, outer_names=("result", "source_reply", "source_warrant", "clock", "source_port")):
    rows = []

    def visit(node, names):
        if not isinstance(node, dict) or len(node) != 1:
            raise ValueError("expected a reply schema constructor")
        tag, args = next(iter(node.items()))
        if tag == "return":
            fields(args, ["type", "term"])
            rows.append([0, *ty(scoped(args["type"], names)), *term(scoped(args["term"], names))])
        elif tag == "read":
            fields(args, ["type", "then"], ["as"])
            name = args.get("as")
            if "as" in args and (not isinstance(name, str) or not name.isidentifier()):
                raise ValueError("a reply field name must be an identifier")
            visit(args["then"], (name, *names))
            rows.append([1, *ty(scoped(args["type"], names))])
        elif tag == "if":
            fields(args, ["equal", "then", "else"])
            left, right = sequence(args["equal"], "equal", 2)
            visit(args["then"], names)
            visit(args["else"], names)
            rows.append([2, *term(scoped(left, names)), *term(scoped(right, names))])
        else:
            raise ValueError(f"unknown reply schema constructor {tag!r}")

    visit(schema, outer_names)
    return [len(rows), *(word for row in rows for word in (len(row), *row))]


def new_field_archive(issued, reply, schema):
    flight = [nat(x) for x in sequence(issued, "issued")]
    return [nat(reply), 0, *encode_schema(schema), *flight]


def field_packet(doc):
    if "archive" in doc:
        fields(doc, ["op", "archive"], ["facts", "extra"])
        archive = [nat(x) for x in sequence(doc["archive"], "archive")]
    else:
        fields(doc, ["op", "issued", "reply", "schema"], ["facts", "extra"])
        archive = new_field_archive(doc["issued"], doc["reply"], doc["schema"])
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
    if reply == [0]:
        return dict(status="invalid-stream", accepted=False)
    if reply[:1] in ([2], [6]):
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
