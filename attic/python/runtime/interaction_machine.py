"""First-order source and addressed reply values for a mounted guarded resident.

The native resident worker validates source tables, compiles the wire stack,
and executes the joint program. Host code encodes the tables, associates a
displayed offer with its issuing graph, and records accepted full messages.
"""
from dataclasses import dataclass, field

from .vat import Refused


def _nat(value):
    if type(value) is not int or value < 0:
        raise Refused("machine words must be natural numbers")
    return value


def _sequence(items):
    if not isinstance(items, (tuple, list)):
        raise Refused("expected a sequence in resident code")
    return items


def _list(items, encode):
    items = _sequence(items)
    return [len(items), *(word for item in items for word in encode(item))]


def _triple(item):
    if len(_sequence(item)) != 3:
        raise Refused("expected three natural words")
    return list(map(_nat, item))


def _node(row):
    if len(_sequence(row)) != 3:
        raise Refused("resident state requires label, mode and transitions")
    name, mode, branches = row
    if mode not in ("signal", "event"):
        raise Refused("resident source must declare signal or event")
    return [_nat(name), int(mode == "event"), *_list(branches, _triple)]


def _mapping(row):
    if len(_sequence(row)) != 3:
        raise Refused("wire row requires inner label, outward label and reply routes")
    inner, outer, routes = row
    return [_nat(inner), _nat(outer), *_list(routes, _triple)]


def wire_words(stack):
    return _list(stack, lambda wire: _list(wire, lambda state: _list(state, _mapping)))


def reply_words(ticket, tag, body=()):
    """Address a reply to the precise published occurrence of an open offer."""
    return (*map(_nat, _sequence(ticket)), _nat(tag), *_list(body, lambda word: [_nat(word)]))


def _ask(exchange, request):
    return tuple(map(_nat, _sequence(exchange(request))))


def _success(answer, prefix):
    if len(answer) < prefix or answer[0] != 1:
        raise Refused("resident worker refused the source, state or archived reply")
    return answer[prefix:]


def _offer(encoded):
    if (len(encoded) < 3 or encoded[1] not in (0, 1)
            or len(encoded) != 3 + 2 * encoded[2]):
        raise Refused("malformed resident offer from worker")
    return tuple(encoded)


def _name(text):
    return (len(text), *map(ord, text))


@dataclass
class Mounted:
    name: str
    exchange: object
    code: tuple
    entry: int
    pc: int
    offer: tuple
    history: list = field(default_factory=list)

    @classmethod
    def install(cls, name, options, exchange):
        entry = _nat(options["entry"])
        source = _list(options["resident"], _node)
        stack = wire_words(options["wires"])
        installed = _ask(exchange, [1, entry, *source, *stack])
        code = _success(installed, 2)
        if not code:
            raise Refused("resident worker returned no compiled code")
        pc = installed[1]
        offered = _ask(exchange, [2, pc, *code])
        return cls(name, exchange, code, pc, pc, _offer(_success(offered, 1)))

    def ticket(self, origin):
        # The descriptor remains the prefix so that a typed UI can project its label.
        return (*self.offer, len(self.history), *_name(self.name), *_name(origin))

    def consume(self, words, ticket, mode):
        if words is None or mode != ("event" if self.offer[1] else "signal"):
            return False
        if words[:len(ticket)] != ticket:
            return False
        tail = words[len(ticket):]
        if len(tail) < 2 or len(tail) != 2 + tail[1]:
            return False
        msg = self.offer + tail
        response = _ask(self.exchange, [3, self.pc, *self.code, *msg])
        if not response:
            return False
        self._commit(msg, response)
        return True

    def _commit(self, msg, response):
        offer = _offer(_success(response, 2))
        self.pc, self.offer = response[1], offer
        self.history.append(msg)

    def replay(self, history, allowed=None):
        """Recover a control from admitted rows. An explicit receiving cut audits each row."""
        def message(words):
            msg = tuple(map(_nat, _sequence(words)))
            if len(msg) < 3:
                raise Refused("incomplete archived offer")
            end = 3 + 2 * msg[2]
            _offer(msg[:end])
            if len(msg) < end + 2 or len(msg) != end + 2 + msg[end + 1]:
                raise Refused("malformed archived reply")
            return msg

        def approved(row):
            if len(_sequence(row)) != 2:
                raise Refused("archive permission needs a compiled PC and a full message")
            return [_nat(row[0]), *message(row[1])]

        tape = tuple(message(m) for m in _sequence(history))
        args = [self.entry, *self.code]
        if allowed is not None:
            args.extend(_list(allowed, approved))
        args.extend(_list(tape, lambda m: m))
        result = _ask(self.exchange, [5 if allowed is None else 6, *args])
        if len(result) == 4 and result[0] == 0:
            raise ReplayRefused(*result[1:])
        if len(result) != 2 or result[0] != 1:
            raise Refused("resident worker refused the replay packet")
        pc = result[1]
        offered = _ask(self.exchange, [2, pc, *self.code])
        self.offer = _offer(_success(offered, 1))
        self.pc, self.history = pc, list(tape)


class ReplayRefused(Refused):
    def __init__(self, offset, pc, reason):
        self.offset, self.pc, self.reason = offset, pc, reason
        reasons = ("image", "offer", "permission", "transition")
        label = reasons[reason] if reason < len(reasons) else "unknown reason"
        super().__init__(f"resident archive stopped at message {offset}, control {pc}: {label}")
