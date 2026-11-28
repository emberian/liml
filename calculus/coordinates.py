"""Source notation for readouts of an archived reply in a changed coordinate system."""
from typing import NamedTuple

from calculus.conversion import frame_result_type
from calculus.notation import fields, nat, sequence
from calculus.requests import case_pairs, profile, ticket_receipt
from runtime.language import decimal_integer


COORDINATE_OPS = frozenset(("seal-coordinate", "return-coordinate", "observe-coordinate"))


class _Readout(NamedTuple):
    kind: str
    operands: tuple = ()
    children: tuple = ()


_TAGS = {"fail": 0, "const": 1, "field": 2, "lookup": 3, "if": 4, "then": 5,
         "orElse": 6, "rows": 7, "width": 8}
_ARITIES = {"if": 4, "then": 2, "orElse": 2}
_FAIL = _Readout("fail")


def _constant(value):
    return _Readout("const", (value,))


def _channel(channel):
    fields(channel, ["name", "program"])
    return nat(channel["name"]), channel["program"]


def _pull(term, view):
    """Compile a readout over virtual rows into the host row language (dcv_pull)."""
    if term.kind == "rows":
        return _constant(len(view))
    if term.kind in ("width", "field"):
        row = term.operands[0]
        if row >= len(view):
            return _FAIL
        width, cells = view[row]
        if term.kind == "width":
            return width
        col = term.operands[1]
        return cells[col] if col < len(cells) else _FAIL
    if term.kind == "then":
        first, second = term.children
        value = _pull(first, view)
        if view:
            width, cells = view[0]
            focused = [(width, (value, *cells[1:])), *view[1:]]
        else:
            focused = [(_constant(1), (value,))]
        return _Readout("if", children=(value, value, _pull(second, focused), _FAIL))
    if not term.children:
        return term
    return _Readout(term.kind, term.operands, tuple(_pull(child, view) for child in term.children))


def _on_view(arg):
    fields(arg, ["readouts", "names", "program"])
    channels = {}
    for channel in sequence(arg["readouts"], "readouts"):
        name, program = _channel(channel)
        # ALOOKUP uses the first declaration. Check every authored program.
        channels.setdefault(name, _readout_term(program))
    view = []
    for name in _words(arg["names"], "names"):
        value = channels.get(name, _FAIL)
        defined_width = _Readout("if", children=(value, value, _constant(2), _FAIL))
        width = _Readout("orElse", children=(defined_width, _constant(1)))
        view.append((width, (_constant(name), value)))
    return _pull(_readout_term(arg["program"]), view)


def _readout_term(program):
    if program == "fail":
        return _FAIL
    if program == "rows":
        return _Readout("rows")
    if not isinstance(program, dict) or len(program) != 1:
        raise ValueError("a coordinate readout must have one constructor")
    op, arg = next(iter(program.items()))
    if op == "on-view":
        return _on_view(arg)
    if op == "const":
        return _constant(nat(arg))
    if op == "field":
        row, col = sequence(arg, op, 2)
        return _Readout(op, (nat(row), nat(col)))
    if op == "width":
        return _Readout(op, (nat(arg),))
    if op == "lookup":
        fields(arg, ["input", "table"])
        table = case_pairs(arg["table"], "lookup table")
        operands = (len(table), *(n for pair in table for n in pair))
        return _Readout(op, operands, (_readout_term(arg["input"]),))
    if op not in _ARITIES:
        raise ValueError(f"unknown coordinate readout constructor {op!r}")
    return _Readout(op, children=tuple(_readout_term(child) for child in sequence(arg, op, _ARITIES[op])))


def readout_words(program):
    """Emit the existing postfix instructions after expanding authored named views."""
    result = []

    def emit(term):
        for child in term.children:
            emit(child)
        result.append(_TAGS[term.kind])
        result.extend(term.operands)

    emit(_readout_term(program))
    return result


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
            name, program = _channel(channel)
            code = readout_words(program)
            image.extend([name, len(code), *code])
        for row in history:
            image.extend([len(row), *row])
        image.extend(issued)
        facts = sequence(doc.get("facts", []), "facts")
        return [34, 0, len(facts), *profile(facts), *image]

    required = ["op", "frame", "observations"]
    if op == "observe-coordinate":
        required.append("observer")
    fields(doc, required, ["facts"])
    frame = _words(doc["frame"], "sealed coordinate frame")
    observed = _observations(doc["observations"])
    facts = sequence(doc.get("facts", []), "facts")
    opening = [1, len(observed), len(facts), *(n for pair in observed for n in pair),
               *profile(facts), *frame]
    if op == "observe-coordinate":
        code = readout_words(doc["observer"])
        return [35, len(code), *code, *opening]
    return [34, *opening]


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


def _optional_readout(reply, pos):
    if pos < len(reply):
        if reply[pos] == 0:
            return None, pos + 1
        if reply[pos] == 1 and pos + 1 < len(reply):
            return reply[pos + 1], pos + 2
    raise RuntimeError("invalid optional readout in coordinate observer result")


def _observer_verdict(reply):
    if reply[:1] == [14]:
        value, end = _optional_readout(reply, 1)
        if end == len(reply):
            return dict(accepted=True, status="common", value=value)
    if reply[:1] == [15] and len(reply) >= 5:
        first = reply[1]
        old_first, pos = _optional_readout(reply, 2)
        if pos < len(reply):
            second = reply[pos]
            old_second, end = _optional_readout(reply, pos + 1)
            if end == len(reply) and first != second and old_first != old_second:
                return dict(accepted=False, status="conflict", witnesses=[
                    dict(candidate=first, value=old_first), dict(candidate=second, value=old_second)])
    raise RuntimeError("unexpected coordinate observer result from the worker")


def coordinate_verdict(doc, reply):
    if doc["op"] == "observe-coordinate" and (reply == [6, 0] or any(type(n) is not int or n < 0 for n in reply)):
        raise RuntimeError("invalid coordinate observer result")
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
    if doc["op"] in ("return-coordinate", "observe-coordinate") and reply == [12]:
        return dict(accepted=False, status="empty-fiber", candidates=[])
    if doc["op"] == "observe-coordinate":
        return _observer_verdict(reply)
    if doc["op"] == "return-coordinate":
        if reply[:1] == [13] and len(reply) >= 3 and len(reply) == 3 + reply[1] + reply[2]:
            stop = 3 + reply[1]
            return dict(accepted=False, status="ambiguous", candidates=reply[3:stop],
                        discriminators=reply[stop:])
        if len(reply) == 10 and reply[0] == 1:
            issued = _issued_from_frame(doc["frame"])
            return dict(accepted=True, status="returned", **ticket_receipt(reply, frame_result_type(issued)))
    raise RuntimeError("unexpected coordinate result from the worker")
