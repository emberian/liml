"""Compile AuthoredResidentWords.Producer into lexical vat source and read its exact primitive history.

The ground wire sends (destination, (kind, tag)) and returns (ticket, flag).
Logical destination is carried in the payload. The vat's physical address is
recorded independently by its existing routing machinery.
"""

from dataclasses import dataclass
from itertools import count

from runtime.operation_program import OperationAnswer, OperationCursor, OperationProgram, decode_value
from runtime.scoped_operations import CallReceipt
from runtime.vat import Refused


BOOL = "Bool"
BITS = ("Pair", BOOL, BOOL)
WIRE = ("Pair", BOOL, BITS)
PRIMITIVE = {"wire": (WIRE, BITS)}


class _Reader:
    def __init__(self, words):
        self.words = iter(words)

    def word(self):
        n = next(self.words, None)
        if type(n) is not int or n < 0:
            raise Refused("invalid or truncated authored resident program")
        return n

    def bit(self):
        n = self.word()
        if n > 1:
            raise Refused("expected an authored Boolean or mode")
        return bool(n)

    def expr(self, n):
        match self.word():
            case 0:
                return "lit", self.bit()
            case 1:
                i = self.word()
                if i >= n:
                    raise Refused("unbound authored slot")
                return "ref", i
            case 2:
                return "mux", self.expr(n), self.expr(n), self.expr(n)
        raise Refused("unknown authored expression")

    def wire(self, n):
        return self.expr(n), self.expr(n), self.expr(n)

    def method(self, n):
        match self.word():
            case 0:
                return "ask", self.wire(n), self.method(n + 2)
            case 1:
                return "if", self.expr(n), self.method(n), self.method(n)
            case 2:
                return "deliver", self.expr(n), self.expr(n + 2), self.expr(n + 2)
        raise Refused("unknown authored method")

    def producer(self, n):
        match self.word():
            case 0:
                return "offer", self.bit(), self.expr(n), self.expr(n), self.method(n + 2)
            case 1:
                return "ask", self.wire(n), self.producer(n + 2)
            case 2:
                return "if", self.expr(n), self.producer(n), self.producer(n)
        raise Refused("unknown authored producer")


def _var(name):
    return {"param": name}


def _expr(term, env):
    match term:
        case ("lit", b):
            return b
        case ("ref", i):
            return env[i]
        case ("mux", b, x, y):
            return {"if": [_expr(b, env), _expr(x, env), _expr(y, env)]}


def _pair(x, y):
    return {"pair": [x, y]}


def _record(items, pair):
    head, *tail = items
    return pair(head, _record(tail, pair)) if tail else head


def _wire(q, env):
    return _record([_expr(e, env) for e in q], _pair)


def _post(name, env):
    return ({"snd": _var(name)}, {"fst": _var(name)}, *env)


def _perform(op, arg, name, rest):
    return {"perform": {"op": op, "arg": arg, "bind": name, "then": rest}}


def _run(inputs, operations, result, body, name, rest):
    prog = OperationProgram.compile(inputs, operations, result, body)
    return {"run": {"program": prog.source(), "inputs": {v: v for v in inputs},
                    "operations": {v: v for v in operations}, "bind": name, "then": rest}}


_READBACK = _record(["Nat", BOOL, BOOL, BOOL, BOOL, BOOL, BOOL], lambda a, b: ("Pair", a, b))


class _Lower:
    def __init__(self, *, audit):
        self.audit = audit
        self.fresh = count()

    def name(self, stem):
        return f"{stem}{next(self.fresh)}"

    def method(self, node, env, target, finish):
        match node:
            case ("if", b, yes, no):
                return {"if": [_expr(b, env), self.method(yes, env, target, finish),
                               self.method(no, env, target, finish)]}
            case ("ask", wire, rest):
                name = self.name("reply")
                return _perform("wire", _wire(wire, env), name, self.method(rest, _post(name, env), target, finish))
            case ("deliver", tag, ticket, badge):
                name = self.name("final")
                env2 = _post(name, env)
                end = finish(_expr(ticket, env2), _expr(badge, env2))
                return _perform("wire", _pair(target, _pair(True, _expr(tag, env))), name, {"return": end})

    def producer(self, node, env, world, inputs, depth=0):
        match node:
            case ("if", b, yes, no):
                a = self.producer(yes, env, world, inputs, depth)
                z = self.producer(no, env, world, inputs, depth)
                if self.audit:
                    return {"if": [_expr(b, env), a, z]}
                name = self.name("test")
                return _run(inputs, {}, BOOL, {"return": _expr(b, env)}, name,
                            {"if": {"test": name, "then": a, "else": z}})
            case ("ask", wire, rest):
                name = self.name("reply")
                later = self.producer(rest, _post(name, env), _expr(wire[0], env), {**inputs, name: BITS}, depth + 1)
                if self.audit:
                    return _perform("wire", _wire(wire, env), name, later)
                call = _perform("wire", _wire(wire, env), "value", {"return": _var("value")})
                return _run(inputs, PRIMITIVE, BITS, call, name, later)
            case ("offer", packet, key, argument, method):
                key, argument = _expr(key, env), _expr(argument, env)
                if self.audit:
                    target = argument if packet else key
                    def finish(ticket, badge):
                        return _record([depth, packet, key, world, argument, ticket, target if packet else badge], _pair)
                    return self.method(method, (argument, world, *env), target, finish)
                parameter = _var("actual")
                result_type = BITS if packet else BOOL
                target = parameter if packet else key
                body = self.method(method, (parameter, world, *env), target,
                                   lambda ticket, badge: _pair(target, ticket) if packet else ticket)
                handler = OperationProgram.compile({**inputs, "actual": BOOL}, PRIMITIVE, result_type, body)
                call = _perform("driver", argument, "value", {"return": _var("value")})
                invoke = _run(inputs, {"driver": (BOOL, result_type)}, result_type, call, "result", {"return": "result"})
                install = {"install": {"op": "decl", "handler": handler.source(), "argument": "actual",
                                       "as": "driver", "then": invoke}}
                return {"declare": {"argument": BOOL, "reply": result_type, "bind": "decl", "then": install}}


@dataclass(frozen=True)
class Returned:
    packet: bool
    captured_key: bool
    call_world: bool
    argument: bool
    ticket: bool
    field: bool  # Scalar orientation badge or packet destination.
    driver: CallReceipt
    producer_calls: tuple

    @property
    def destination(self):
        return self.argument if self.packet else self.captured_key


@dataclass(frozen=True)
class Compiled:
    arity: int
    source: dict
    readback: OperationProgram

    def _inputs(self, world, slots):
        if len(slots) != self.arity or any(type(b) is not bool for b in (world, *slots)):
            raise Refused("authored resident entry requires a Boolean world and one Boolean per slot")
        return {"world": world, **{f"slot{i}": b for i, b in enumerate(slots)}}

    def reconstruct(self, kernel, primitive, world, slots, producer_calls, driver, *, installed):
        """Replay previously admitted receipts against the pinned primitive and driver.

        Custody and admission belong to the vat that produced or reopened the
        native receipts. This checks the source projection over that history.
        """
        if driver.binding != installed:
            raise Refused("authored return belongs to another installed driver")
        if (primitive.operation.argument, primitive.operation.result) != (WIRE, BITS):
            raise Refused("authored primitive has a different wire interface")
        prior = tuple(producer_calls)
        state = self.readback.cursor(kernel, self._inputs(world, slots))
        for call in (*prior, *driver.children):
            if not isinstance(state, OperationCursor) or call.binding != primitive or state.call.operation != "wire":
                raise Refused("authored primitive history differs at a call")
            if call.row[:-1] != call.question or decode_value(WIRE, call.question[-1]) != state.call.argument:
                raise Refused("authored primitive receipt has a different request")
            state = state.resume(kernel, OperationAnswer(decode_value(BITS, call.row[-1]), (call.row,)))
        if isinstance(state, OperationCursor):
            raise Refused("authored primitive history ends before the next reply")
        count_before_offer, (packet, (key, (call_world, (arg, (ticket, field))))) = state.value
        result_type = BITS if packet else BOOL
        operation = driver.binding.operation
        if (count_before_offer != len(prior) or operation.argument != BOOL or operation.result != result_type
                or driver.row[:-1] != driver.question or decode_value(BOOL, driver.question[-1]) != arg
                or decode_value(result_type, driver.row[-1]) != ((field, ticket) if packet else ticket)):
            raise Refused("installed operation return disagrees with the selected offer")
        return Returned(packet, key, call_world, arg, ticket, field, driver, prior)

    def execute(self, vat, primitive, world, slots=()):
        inputs = self._inputs(world, slots)
        start = len(vat.evaluations)
        vat.evaluate(self.source, operations={"wire": primitive}, values=inputs)
        # Only run forms populate evaluations. Pure branch tests make no calls.
        # The final run always invokes the single, freshly installed driver.
        evaluations = vat.evaluations[start:]
        driver, = evaluations[-1].calls
        prior = [c for result in evaluations[:-1] for c in result.calls]
        return self.reconstruct(vat.fabric.kernel, primitive, world, slots, prior, driver, installed=driver.binding)


def compile_words(words, arity=0):
    """Read one authored producer at the supplied slot depth and emit ordinary vat source.

    Python and the existing operation compiler recursively traverse the
    syntax. The proof codec in Agda has structural termination on the words.
    """
    if type(arity) is not int or arity < 0:
        raise Refused("expected a natural authored context width")
    r = _Reader(words)
    try:
        tree = r.producer(arity)
    except RecursionError as error:
        raise Refused("authored source exceeds the host parser stack") from error
    sentinel = object()
    if next(r.words, sentinel) is not sentinel:
        raise Refused("trailing words after authored producer")
    names = [f"slot{i}" for i in range(arity)]
    env = tuple(map(_var, names))
    inputs = {name: BOOL for name in ("world", *names)}
    try:
        source = _Lower(audit=False).producer(tree, env, _var("world"), inputs)
        body = _Lower(audit=True).producer(tree, env, _var("world"), inputs)
        return Compiled(arity, source, OperationProgram.compile(inputs, PRIMITIVE, _READBACK, body))
    except RecursionError as error:
        raise Refused("authored source exceeds the host compiler stack") from error
