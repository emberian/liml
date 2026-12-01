"""Lexically typed clients and handlers for scoped, source-defined operations.

The host resolves a requested lexical operation at its live handler scope.
Both clients and handlers use the same source. Every scalar expression and
branch test runs on the existing resident expression VM (vat opcode 8).

An itinerary operand [reply binder, case id, step, field] reads the selected
payment derivation from its donor toward its receiving case. "present" tests
for a recorded step. A body-level conditional can guard a numeric field read
at that step. All operands of a pure expression require their evidence.
"""
from dataclasses import dataclass
from math import isqrt
from types import MappingProxyType

from . import json_words, language
from .scoped_family import carrier_type, family_source, family_type, is_family, plain_type as value_type
from .vat import Refused


def _name(s):
    if not language._param_name(s):
        raise Refused("expected a nonempty lexical name")
    return s


def _tuple(value, size=None):
    if not isinstance(value, (tuple, list)) or (size is not None and len(value) != size):
        raise Refused("unexpected operation source or value arity")
    return value


def reply_type(t):
    """A result family may refine the whole reply to an operation."""
    return family_type(t) if is_family(t) else value_type(t)


def _nat(word):
    if not language._natural(word):
        raise Refused("expected an operation natural")
    return word


def _flatten(t, value):
    if t == "Nat":
        return (_nat(value),)
    if t == "Bool":
        if type(value) is not bool:
            raise Refused("expected an operation boolean")
        return (int(value),)
    a, b = _tuple(value, 2)
    return (*_flatten(t[1], a), *_flatten(t[2], b))


def _unflatten(t, words):
    if t == "Nat":
        return _nat(next(words))
    if t == "Bool":
        n = _nat(next(words))
        if n > 1:
            raise Refused("operation word does not inhabit Bool")
        return bool(n)
    return _unflatten(t[1], words), _unflatten(t[2], words)


def freeze_value(t, value):
    """Validate a binding and copy every product into immutable lexical cells."""
    t = carrier_type(t)
    return _unflatten(t, iter(_flatten(t, value)))


def _freeze_answer(v):
    if type(v) is bool or language._natural(v):
        return v
    a, b = _tuple(v, 2)
    return _freeze_answer(a), _freeze_answer(b)


def encode_value(t, value):
    """Inject a value into one receipt field at its declared type."""
    t = carrier_type(t)
    if isinstance(t, str):
        return _flatten(t, value)[0]
    a, b = _tuple(value, 2)
    x, y = encode_value(t[1], a), encode_value(t[2], b)
    return (x + y) * (x + y + 1) // 2 + y


def decode_value(t, word):
    t, word = carrier_type(t), _nat(word)
    if isinstance(t, str):
        return _unflatten(t, iter((word,)))
    diagonal = (isqrt(8 * word + 1) - 1) // 2
    y = word - diagonal * (diagonal + 1) // 2
    return decode_value(t[1], diagonal - y), decode_value(t[2], y)


def _width(t):
    return 1 if isinstance(t, str) else _width(t[1]) + _width(t[2])


def _rows(rows):
    return tuple(tuple(_nat(n) for n in _tuple(row, 8)) for row in _tuple(rows))


@dataclass(frozen=True)
class OperationAnswer:
    value: object
    rows: tuple = ()

    def __post_init__(self):
        object.__setattr__(self, "value", _freeze_answer(self.value))
        object.__setattr__(self, "rows", _rows(self.rows))


@dataclass(frozen=True)
class FamilyAnswer(OperationAnswer):
    """An issued dependent reply whose proof is checked on resumption."""
    proof: object = None

    @property
    def warrants(self):
        return self.proof.claims


@dataclass(frozen=True)
class OperationCall:
    operation: str
    argument: object


@dataclass(frozen=True)
class OperationReturn:
    value: object


def _form(source):
    try:
        return language._one_form(source)
    except ValueError as exc:
        raise Refused(str(exc)) from exc


_WARRANT_FIELDS = ("root", "question", "witness")
_ITINERARY_FIELDS = ("label", "alternative", "world", "branch", "epoch")


@dataclass(frozen=True)
class _ProofRead:
    name: str
    case: int
    field: str
    offset: int | None = None

    def value(self, segments, paths):
        proof = segments[self.name].proof
        if self.offset is None:
            claim = next((item[1:] for item in proof.claims if item[0] == self.case), None)
            row, fields = claim, _WARRANT_FIELDS
        else:
            from .scoped_family_session import itinerary

            key = self.name, self.case
            if key not in paths:
                paths[key] = itinerary(proof, self.case)
            steps = paths[key]
            row = steps[self.offset] if self.offset < len(steps) else None
            fields = _ITINERARY_FIELDS
        if self.field == "present":
            return int(row is not None)
        if row is None:
            if self.offset is None:
                raise Refused("operation warrant projection requires an active case")
            raise Refused("operation itinerary projection requires a recorded payment step")
        return _nat(row[fields.index(self.field)])


class _Reads:
    def __init__(self):
        self.count = 0
        self.selectors = {}
        self.projections = {}

    def local(self, binder, index, field):
        selector = binder, index
        slot = self.selectors.setdefault(selector, len(self.selectors))
        return {"param": f"{slot}/{field}"}

    def proof(self, selector):
        slot = self.projections.setdefault(selector, len(self.projections))
        return {"witness": slot}

    def compile(self, leaves, size):
        # All source-level value names have already become lexical field reads.
        # Only compiler-generated names for selected receipt fields remain.
        start = size + self.count
        aliases = {f"{slot}/{field}": {"field": [start + slot, field]}
                   for slot in self.selectors.values() for field in language.FIELDS}
        return tuple(tuple(language._operand(leaf, start + len(self.selectors), len(self.projections), aliases).tape)
                     for leaf in leaves)


def _expr(source, env, size, reads):
    """Elaborate products into scalar residentSource expressions in binder order."""
    if type(source) is bool:
        return "Bool", (int(source),)
    if language._natural(source):
        return "Nat", (source,)
    op, arg = _form(source)
    if op == "param":
        if _name(arg) not in env:
            raise Refused("unbound operation program value")
        t, first, _ = env[arg]
        return t, tuple({"field": [i, "answer"]} for i in range(first, first + _width(t)))
    if op == "receipt":
        binder, index, name = _tuple(arg, 3)
        if _name(binder) not in env or not env[binder][2]:
            raise Refused("receipt requires a preceding operation reply binder")
        if index != "return":
            _nat(index)
        if name not in language.FIELDS:
            raise Refused("unknown operation receipt field")
        return "Nat", (reads.local(binder, index, name),)
    if op in ("warrant", "itinerary"):
        offset = None
        if op == "itinerary":
            binder, case, index, field = _tuple(arg, 4)
            offset = _nat(index)
            fields = _ITINERARY_FIELDS
        else:
            binder, case, field = _tuple(arg, 3)
            fields = _WARRANT_FIELDS
        _nat(case)
        if _name(binder) not in env or not is_family(env[binder][2]):
            raise Refused(f"{op} requires a preceding dependent operation reply binder")
        if case not in (item[0] for item in env[binder][2][3]):
            raise Refused(f"{op} case outside the bound reply family")
        if field != "present" and field not in fields:
            raise Refused(f"unknown operation {op} projection")
        selector = _ProofRead(binder, case, field, offset)
        return "Bool" if field == "present" else "Nat", (reads.proof(selector),)
    if op in ("field", "evidence"):
        index, name = _tuple(arg, 2)
        if name not in language.FIELDS:
            raise Refused("unknown operation evidence field")
        reads.count = max(reads.count, _nat(index) + 1)
        return "Nat", ({"field": [size + index, name]},)
    if op in ("fst", "snd"):
        t, items = _expr(arg, env, size, reads)
        if isinstance(t, str):
            raise Refused("projection requires a pair")
        cut = _width(t[1])
        return (t[1], items[:cut]) if op == "fst" else (t[2], items[cut:])
    if op not in ("pair", "add", "eq", "if"):
        raise Refused("unknown operation expression")
    children = [_expr(child, env, size, reads) for child in _tuple(arg, 3 if op == "if" else 2)]
    (s, left), (t, right) = children[:2]
    if op == "pair":
        return ("Pair", s, t), (*left, *right)
    if op == "add" and s == t == "Nat":
        return "Nat", ({"add": [left[0], right[0]]},)
    if op == "eq" and s == t:
        tests = [{"eq": [a, b]} for a, b in zip(left, right)]
        test = tests[-1]
        for earlier in reversed(tests[:-1]):
            test = {"if": [earlier, test, 0]}
        return "Bool", (test,)
    if op == "if" and s == "Bool" and t == children[2][0]:
        otherwise = children[2][1]
        return t, tuple({"if": [left[0], a, b]} for a, b in zip(right, otherwise))
    raise Refused(f"ill-typed operation expression {op}")


@dataclass(frozen=True)
class _Expression:
    type: object
    tapes: tuple
    evidence_count: int

    selectors: tuple
    projections: tuple

    def evaluate(self, kernel, bindings, evidence, segments):
        if len(evidence) < self.evidence_count:
            raise Refused("operation expression requires a missing evidence row")
        rows = [*bindings, *evidence[:self.evidence_count]]
        for name, index in self.selectors:
            segment = segments[name].rows
            if not segment or (index != "return" and index >= len(segment)):
                raise Refused("operation expression requires a missing bound receipt")
            rows.append(segment[-1 if index == "return" else index])
        paths = {}
        values = [selector.value(segments, paths) for selector in self.projections]
        return _unflatten(self.type, (kernel.evaluate(rows, language.resolve_witnesses(tape, values))
                                      for tape in self.tapes))


def _compile_expr(source, expected, env, size):
    # Pure products and choices require the evidence of all operands, even
    # when a following projection emits just one of their scalar VM leaves.
    reads = _Reads()
    actual, leaves = _expr(source, env, size, reads)
    if expected != actual:
        raise Refused("operation expression has the wrong result type")
    return _Expression(actual, reads.compile(leaves, size), reads.count, tuple(reads.selectors),
                       tuple(reads.projections))


def _body(source, result, env, size, operations):
    op, arg = _form(source)
    if op == "return":
        return op, _compile_expr(arg, result, env, size)
    if op == "if":
        condition, yes, no = _tuple(arg, 3)
        return (op, _compile_expr(condition, "Bool", env, size),
                _body(yes, result, env, size, operations), _body(no, result, env, size, operations))
    if op == "perform" and isinstance(arg, dict) and arg.keys() == {"op", "arg", "bind", "then"}:
        operation, binder = _name(arg["op"]), _name(arg["bind"])
        if operation not in operations or binder in env:
            raise Refused("undeclared operation or repeated lexical binder")
        parameter, answer = operations[operation]
        argument = _compile_expr(arg["arg"], parameter, env, size)
        carrier = carrier_type(answer)
        tail = _body(arg["then"], result, {**env, binder: (carrier, size, answer)},
                     size + _width(carrier), operations)
        return op, operation, argument, binder, answer, tail
    raise Refused("operation body requires return, if, or perform with a continuation")


def _cells(words):
    return [(0, 0, 0, 0, 0, 0, 0, n) for n in words]


@dataclass(frozen=True)
class OperationProgram:
    input_types: MappingProxyType
    operation_types: MappingProxyType
    result_type: object
    _body: tuple
    _source: str

    @classmethod
    def compile(cls, inputs, operations, result, body):
        if not isinstance(inputs, dict) or not isinstance(operations, dict):
            raise Refused("program inputs and operations must be lexical dictionaries")
        types = {_name(name): value_type(t) for name, t in inputs.items()}
        ops = {}
        signatures = {}
        for name, signature in operations.items():
            argument, reply = _tuple(signature, 2)
            argument, reply = value_type(argument), reply_type(reply)
            ops[_name(name)] = argument, reply
            signatures[name] = argument, family_source(reply) if is_family(reply) else reply
        result = value_type(result)
        env, size = {}, 0
        for name in sorted(types):
            env[name] = types[name], size, False
            size += _width(types[name])
        code = _body(body, result, env, size, ops)
        document = {"inputs": types, "operations": signatures, "result": result, "body": body}
        return cls(MappingProxyType(types), MappingProxyType(ops), result, code,
                   json_words.dumps(document, sort_keys=True))

    def source(self):
        """Return an independent JSON document accepted by compile(**document)."""
        return json_words.loads(self._source)

    @classmethod
    def from_source(cls, source):
        if not isinstance(source, dict) or source.keys() != {"inputs", "operations", "result", "body"}:
            raise Refused("expected an operation program declaration and body")
        return cls.compile(**source)

    def cursor(self, kernel, values, answers=(), *, evidence=()):
        """Reconstruct a suspension or terminal observation from its source history."""
        if not isinstance(values, dict) or values.keys() != self.input_types.keys():
            raise Refused("program input bindings do not match its declared context")
        bindings = tuple(row for name in sorted(values)
                         for row in _cells(_flatten(self.input_types[name], values[name])))
        result = _advance(kernel, self._body, bindings, _rows(evidence), MappingProxyType({}))
        for answer in _tuple(answers):
            if isinstance(result, OperationReturn):
                raise Refused("extra replies beyond terminal operation observation")
            result = result.resume(kernel, answer)
        return result

    def run(self, kernel, values, answers=(), *, evidence=()):
        """Return the next lexical call or terminal value at a supplied history."""
        result = self.cursor(kernel, values, answers, evidence=evidence)
        return result.call if isinstance(result, OperationCursor) else result


@dataclass(frozen=True)
class OperationCursor:
    """A forkable source continuation after evaluating the outstanding argument.

    Replaying source reconstructs its lexical state. Resuming this object computes
    only the continuation. The resolver supplies an answer after checking custody
    and matching the entire saved question against the incoming receipt.
    """
    call: OperationCall
    _binder: str
    _reply_type: object
    _tail: tuple
    _bindings: tuple
    _evidence: tuple
    _segments: MappingProxyType

    def resume(self, kernel, answer):
        reply = answer if isinstance(answer, OperationAnswer) else OperationAnswer(answer)
        if is_family(self._reply_type):
            if not isinstance(reply, FamilyAnswer):
                raise Refused("dependent operation reply requires a checked family proof")
            from .scoped_family_session import check_answer
            check_answer(kernel, self._reply_type, self.call.argument, reply, self._evidence, self.call.operation)
        elif isinstance(reply, FamilyAnswer):
            raise Refused("family proof does not belong to this ordinary operation reply")
        cells = tuple(_cells(_flatten(carrier_type(self._reply_type), reply.value)))
        segments = MappingProxyType({**self._segments, self._binder: reply})
        return _advance(kernel, self._tail, self._bindings + cells, self._evidence + reply.rows, segments)


def _advance(kernel, node, bindings, evidence, segments):
    while node[0] == "if":
        test, yes, no = node[1:]
        node = yes if test.evaluate(kernel, bindings, evidence, segments) else no
    if node[0] == "return":
        return OperationReturn(node[1].evaluate(kernel, bindings, evidence, segments))
    _, alias, operand, binder, reply_type, tail = node
    call = OperationCall(alias, operand.evaluate(kernel, bindings, evidence, segments))
    return OperationCursor(call, binder, reply_type, tail, bindings, evidence, segments)
