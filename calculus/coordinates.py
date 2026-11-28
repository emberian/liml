"""Source notation for readouts of an archived reply in a changed coordinate system."""
from calculus.conversion import frame_result_type
from calculus.notation import fields, nat, sequence
from calculus.requests import case_pairs, profile, ticket_receipt
from runtime.language import decimal_integer


COORDINATE_OPS = frozenset(("seal-coordinate", "return-coordinate"))


def readout_words(program):
    """Compile a partial readout in postfix order, preserving lexical row references."""
    if program == "fail":
        return [0]
    if program == "rows":
        return [7]
    if not isinstance(program, dict) or len(program) != 1:
        raise ValueError("a coordinate readout must have one constructor")
    op, arg = next(iter(program.items()))
    if op == "const":
        return [1, nat(arg)]
    if op == "field":
        row, col = sequence(arg, op, 2)
        return [2, nat(row), nat(col)]
    if op == "width":
        return [8, nat(arg)]
    if op == "lookup":
        fields(arg, ["input", "table"])
        table = case_pairs(arg["table"], "lookup table")
        return [*readout_words(arg["input"]), 3, len(table), *(n for pair in table for n in pair)]
    ops = {"if": (4, 4), "then": (5, 2), "orElse": (6, 2)}
    if op not in ops:
        raise ValueError(f"unknown coordinate readout constructor {op!r}")
    tag, arity = ops[op]
    children = sequence(arg, op, arity)
    return [*(n for child in children for n in readout_words(child)), tag]


def coordinate_key(image):
    """Exact natural naming the sealed words in a modern observation fact."""
    # Write the little-endian clock code most significant bit first. The
    # base-2 conversion handles large identifiers without a decimal roundtrip.
    bits = bytearray(b"1")
    for word in reversed(image):
        bits.extend(b"0")
        if nat(word):
            for digit in format(word, "b"):
                bits.extend(b"11" if digit == "1" else b"01")
    return int(bits, 2)


def _words(value, label):
    return [nat(word) for word in sequence(value, label)]


def _observations(value):
    if isinstance(value, dict):
        pairs = []
        for name, observed in value.items():
            if isinstance(name, str):
                if not name.isascii() or not name.isdecimal() or (len(name) > 1 and name[0] == "0"):
                    raise ValueError("observation map keys must be canonical decimal channel names")
                name = decimal_integer(name)
            pairs.append((nat(name), nat(observed)))
        return pairs
    return case_pairs(value, "observations")


def coordinate_packet(doc):
    op = doc["op"]
    if op == "seal-coordinate":
        fields(doc, ["op", "issued", "scope", "domain", "readouts"], ["history", "facts"])
        issued = _words(doc["issued"], "issued frame")
        domain = _words(doc["domain"], "old reply domain")
        readouts = sequence(doc["readouts"], "readouts")
        history = [_words(row, "history row") for row in sequence(doc.get("history", []), "history")]
        image = [1, nat(doc["scope"]), len(domain), len(readouts), len(history), *domain]
        for channel in readouts:
            fields(channel, ["name", "program"])
            code = readout_words(channel["program"])
            image.extend([nat(channel["name"]), len(code), *code])
        for row in history:
            image.extend([len(row), *row])
        image.extend(issued)
        facts = sequence(doc.get("facts", []), "facts")
        return [34, 0, len(facts), *profile(facts), *image]

    fields(doc, ["op", "frame", "observations"], ["facts"])
    frame = _words(doc["frame"], "sealed coordinate frame")
    observed = _observations(doc["observations"])
    facts = sequence(doc.get("facts", []), "facts")
    return [34, 1, len(observed), len(facts), *(n for pair in observed for n in pair),
            *profile(facts), *frame]


def _issued_from_frame(image):
    """Locate the original request type for display after a successful native return."""
    if len(image) < 5 or image[0] != 1:
        raise RuntimeError("bad header in admitted coordinate frame")
    _, _, n_domain, n_channels, n_history = image[:5]
    pos = 5 + n_domain
    for _ in range(n_channels):
        if pos + 2 > len(image):
            raise RuntimeError("truncated channel in admitted coordinate frame")
        pos += 2 + image[pos + 1]
    for _ in range(n_history):
        if pos >= len(image):
            raise RuntimeError("truncated history in admitted coordinate frame")
        pos += 1 + image[pos]
    return image[pos:]


def coordinate_verdict(doc, reply):
    if reply == [0]:
        return dict(accepted=False, status="refused")
    if reply == [2]:
        return dict(accepted=False, status="malformed")
    if reply[:1] == [6] and len(reply) >= 2 and len(reply) == 2 + 3 * reply[1]:
        return dict(accepted=False, status="missing-facts",
                    missing_facts=[reply[i:i + 3] for i in range(2, len(reply), 3)])
    if doc["op"] == "seal-coordinate" and reply[:1] == [11] and len(reply) >= 6:
        frame = reply[1:]
        return dict(accepted=True, status="sealed", frame=frame, scope=frame[1],
                    coordinate_key=coordinate_key(frame))
    if doc["op"] == "return-coordinate":
        if reply == [12]:
            return dict(accepted=False, status="empty-fiber", candidates=[])
        if reply[:1] == [13] and len(reply) >= 3 and len(reply) == 3 + reply[1] + reply[2]:
            stop = 3 + reply[1]
            return dict(accepted=False, status="ambiguous", candidates=reply[3:stop],
                        discriminators=reply[stop:])
        if len(reply) == 10 and reply[0] == 1:
            issued = _issued_from_frame(doc["frame"])
            return dict(accepted=True, status="returned", **ticket_receipt(reply, frame_result_type(issued)))
    raise RuntimeError("unexpected coordinate result from the worker")
