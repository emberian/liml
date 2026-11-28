"""Portable evidence for observing a partial reply across future fact donations."""
from calculus.notation import fields, nat, sequence
from calculus.reply import encode_schema
from calculus.requests import profile, term, ty


def _words(xs, name):
    return [nat(x) for x in sequence(xs, name)]


def _rows(rows):
    return [n for row in rows for n in (len(row), *row)]


def _facts(fs):
    return [len(sequence(fs, "facts")), *profile(fs)]


def _address(address):
    if address == "Nat":
        return [0]
    fields(address, ["ground"])
    root, key = sequence(address["ground"], "ground address", 2)
    return [1, nat(root), nat(key)]


def _event(event):
    if isinstance(event, dict) and "field" in event:
        fields(event, ["field"])
        return [0, *_address(event["field"])]
    fields(event, ["result"])
    result = fields(event["result"], ["type", "value"])
    return [1, *_address(result["type"]), nat(result["value"])]


def _screen(screen):
    if screen == "invalid":
        return [0]
    if isinstance(screen, dict) and "needs" in screen:
        fields(screen, ["needs"])
        return [1, *_facts(screen["needs"])]
    fields(screen, ["open"])
    return [2, *_event(screen["open"])]


def _proof(certificate, arity):
    if isinstance(certificate, dict) and "uniform" in certificate:
        fields(certificate, ["uniform"])
        proof = fields(certificate["uniform"], ["seed"], ["branches", "impossible"])
        if "branches" not in proof and "impossible" not in proof:
            raise ValueError("a uniform certificate requires branches or impossible")
        seed = sequence(proof["seed"], "seed", arity)
        branches = _words(proof.get("branches", []), "branches")
        impossible = _words(proof.get("impossible", []), "impossible")
        if 0 in impossible:
            raise ValueError("impossible guard addresses start at 1")
        return 1, [*(nat(x) for x in seed), *branches, *(2 * i + 1 for i in impossible)]
    fields(certificate, ["separator"])
    proof = fields(certificate["separator"], ["left", "right", "donation", "screens"])
    left, right = sequence(proof["screens"], "screens", 2)
    return 0, _rows([_words(proof["left"], "left"), _words(proof["right"], "right"),
                     _facts(proof["donation"]), _screen(left), _screen(right)])


def future_inputs(doc):
    """Encode future-field terms and their proof in the common certificate grammar."""
    arity = nat(doc["arity"])
    kind, proof = _proof(doc["certificate"], arity)
    slots = [n for t in reversed(sequence(doc["slots"], "slots")) for n in term(t)]
    return kind, arity, slots, proof


def future_packet(doc):
    if "archive" in doc:
        fields(doc, ["op", "archive"], ["facts"])
        archive = _words(doc["archive"], "archive")
    else:
        fields(doc, ["op", "arity", "context", "locals", "schema", "slots", "certificate"], ["facts"])
        kind, arity, slots, proof = future_inputs(doc)
        context = [n for a in reversed(sequence(doc["context"], "context")) for n in ty(a)]
        archive = [kind, arity, *encode_schema(doc["schema"], ()),
                   *_rows([context, _words(doc["locals"], "locals"), slots, proof])]
    return [37, *_facts(doc.get("facts", [])), *archive]


def _decode_event(row):
    if len(row) < 2 or row[0] not in (0, 1) or row[1] not in (0, 1):
        raise RuntimeError("invalid future observation event")
    sizes = (2, 4)
    end = sizes[row[1]]
    if len(row) != end + row[0]:
        raise RuntimeError("invalid future observation event width")
    address = "Nat" if row[1] == 0 else {"ground": row[2:4]}
    if row[0] == 0:
        return {"field": address}
    return {"result": {"type": address, "value": row[end]}}


def future_verdict(packet, reply):
    archive = packet[2 + 3 * packet[1]:]
    if reply == [2]:
        return dict(accepted=False, status="malformed", archive=archive)
    if reply == [0]:
        return dict(accepted=False, status="refused", archive=archive)
    if reply == [1] and archive[:1] == [0]:
        return dict(accepted=True, status="separator", archive=archive)
    if archive[:1] == [1]:
        if reply == [1, 0]:
            return dict(accepted=True, status="uniform", descriptor=None, archive=archive)
        if len(reply) >= 5 and reply[:2] == [1, 1]:
            end = 3 + 3 * reply[2]
            if end + 2 <= len(reply):
                debt = [reply[i:i + 3] for i in range(3, end, 3)]
                desc = dict(event=_decode_event(reply[end:]), unpaid=debt)
                return dict(accepted=True, status="uniform", descriptor=desc, archive=archive)
    raise RuntimeError("unexpected hole-future response from the worker")
