"""Lower the executable client fragment of AuthoredResidentScope.Block over imported live operations.

Each inherited operation uses the contextual interface from authored_resident.
A client may introduce more lexical operations at any client cut. Their
methods can perform earlier operations, read either reply field, and issue
physical requests. A native method body itself compiles to OperationProgram.
"""

from dataclasses import dataclass

from calculus.authored_resident import (
    BITS, BOOL, PRIMITIVE, REUSABLE, WIRE, Offer, _Lower, _Reader, _expr,
    _install_reusable, _pair, _perform, _post, _run, _var, _wire, contextual_return,
)
from runtime.operation_program import OperationProgram
from runtime.scoped_operations import Binding
from runtime.vat import Refused


class _Blocks(_Reader):
    def block(self, k, n, provider=False):
        match self.word():
            case 0:
                if provider:
                    return "method", self.method(n)
                return "report", self.expr(n), self.expr(n)
            case 1:
                return "ask", self.wire(n), self.block(k, n + 2, provider)
            case 2:
                index = self.word()
                if index >= k:
                    raise Refused("unbound authored operation slot")
                return "perform", index, self.expr(n), self.block(k, n + 2, provider)
            case 3:
                return "if", self.expr(n), self.block(k, n, provider), self.block(k, n, provider)
            case 4:
                if provider:
                    raise Refused("a running native operation body cannot install a further handler")
                return "local", self.bit(), self.expr(n), self.block(k, n + 2, True), self.block(k + 1, n)
        raise Refused("unknown authored block")


def _links(body):
    """An installed method captures just the operation names its source mentions."""
    if "return" in body:
        return {}
    if "if" in body:
        _, left, right = body["if"]
        return _links(left) | _links(right)
    call = body["perform"]
    name = call["op"]
    return {name: PRIMITIVE["wire"] if name == "wire" else REUSABLE} | _links(call["then"])


class _Emit(_Lower):
    def block(self, node, ops, env, world, inputs, provider=None):
        if node[0] in ("ask", "perform"):
            name = self.name("reply")
            if node[0] == "ask":
                _, q, rest = node
                op, argument, reply_type = "wire", _wire(q, env), BITS
                call_type, cut, env2 = PRIMITIVE["wire"], _expr(q[0], env), _post(name, env)
            else:
                _, index, a, rest = node
                op, argument, reply_type = ops[index], _pair(world, _expr(a, env)), WIRE
                fields = {"snd": _var(name)}
                call_type, cut = REUSABLE, {"fst": _var(name)}
                env2 = ({"snd": fields}, {"fst": fields}, *env)
            tail = self.block(rest, ops, env2, cut, {**inputs, name: reply_type}, provider)
            if provider is not None:
                return _perform(op, argument, name, tail)
            body = _perform(op, argument, "value", {"return": _var("value")})
            return _run(inputs, {op: call_type}, reply_type, body, name, tail)
        match node:
            case ("if", e, t, f):
                yes = self.block(t, ops, env, world, inputs, provider)
                no = self.block(f, ops, env, world, inputs, provider)
                if provider is not None:
                    return {"if": [_expr(e, env), yes, no]}
                test = self.name("test")
                return _run(inputs, {}, BOOL, {"return": _expr(e, env)}, test,
                            {"if": {"test": test, "then": yes, "else": no}})
            case ("local", packet, key, method, client):
                name = self.name("local")
                call = _var("call")
                arg, cut = {"snd": call}, {"fst": call}
                target = arg if packet else _expr(key, env)
                source = self.block(method, ops, (arg, cut, *env), cut, {**inputs, "call": BITS},
                                    (packet, target))
                handler = OperationProgram.compile({**inputs, "call": BITS}, _links(source), WIRE, source)
                return _install_reusable(name, handler, self.block(client, (name, *ops), env, world, inputs))
            case ("method", method):
                packet, target = provider
                return self.method(method, env, target, contextual_return(packet, target))
            case ("report", t, h):
                report = _pair(world, _pair(_expr(t, env), _expr(h, env)))
                return _run(inputs, {}, WIRE, {"return": report}, "report", {"return": "report"})


@dataclass(frozen=True)
class Report:
    world: bool
    result: tuple
    calls: tuple


@dataclass(frozen=True)
class Client:
    operations: int
    arity: int
    source: dict

    def run(self, vat, primitive, handles, world, slots):
        """Execute with bindings already known to the caller, retaining each addressed tree."""
        if (len(handles) != self.operations or len(slots) != self.arity
                or any(type(x) is not bool for x in (world, *slots))):
            raise Refused("authored client entry does not match its lexical scopes")
        values = {"world": world, **{f"slot{i}": x for i, x in enumerate(slots)}}
        ops = {"wire": primitive, **{f"handle{i}": handle for i, handle in enumerate(handles)}}
        for name, binding in ops.items():
            signature = PRIMITIVE["wire"] if name == "wire" else REUSABLE
            if (not isinstance(binding, Binding) or binding not in vat.known
                    or (binding.operation.argument, binding.operation.result) != signature):
                raise Refused("authored client needs an imported binding at its declared interface")
        mark = len(vat.evaluations)
        reached, result = vat.evaluate(self.source, values=values, operations=ops)
        return Report(reached, result, tuple(c for run in vat.evaluations[mark:] for c in run.calls))

    def use(self, vat, primitive, offer: Offer, *, outer_slots=(), outer_handles=()):
        """Enter Publication.use with the fresh operation and suggestion at their newest slots."""
        offer.check_at(vat)
        return self.run(vat, primitive, (offer.binding, *outer_handles), offer.world,
                        (offer.suggested, *outer_slots))


def compile_client(words, operations, arity):
    """Decode one exact supported client block and lower it to the vat's existing language."""
    if any(type(n) is not int or n < 0 for n in (operations, arity)):
        raise Refused("expected natural operation and input scope widths")
    r = _Blocks(words)
    try:
        tree = r.block(operations, arity)
        sentinel = object()
        if next(r.words, sentinel) is not sentinel:
            raise Refused("trailing words after authored client")
        names = tuple(f"slot{i}" for i in range(arity))
        inputs = {name: BOOL for name in ("world", *names)}
        scope = tuple(f"handle{i}" for i in range(operations))
        source = _Emit().block(tree, scope, tuple(map(_var, names)), _var("world"), inputs)
        return Client(operations, arity, source)
    except RecursionError as error:
        raise Refused("authored client exceeds the host compiler stack") from error
