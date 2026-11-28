"""A trusted-cluster interpreter for declaring, exporting and handling fresh operations.

Declaration and handler installation are source forms. Every handler and caller body
uses OperationProgram, and every accepted return is checked by the unchanged vat worker.
A session exposes one demand or return per step, including outstanding remote calls.
"""
from dataclasses import dataclass, field

from .interaction_net import InteractionNet, host_admission
from .operation_program import (
    OperationProgram, OperationAnswer, OperationCall, OperationCursor, OperationReturn,
    decode_value, encode_value, freeze_value, value_type,
)
from .vat import Refused


def _nat(x):
    if type(x) is not int or x < 0:
        raise Refused("a vat address requires natural coordinates")
    return x


def _type_words(t):
    if t == "Nat":
        return (0,)
    if t == "Bool":
        return (1,)
    return (2, *_type_words(t[1]), *_type_words(t[2]))


def _pair(x, y):
    return (x + y) * (x + y + 1) // 2 + y


def _row_packet(head, rows):
    return (*head, len(rows), *(n for row in rows for n in row))


def _read_rows(words, head):
    if len(words) <= head or len(words) != head + 1 + 8 * words[head]:
        raise Refused("the addressed message has a malformed evidence suffix")
    return tuple(tuple(words[i:i + 8]) for i in range(head + 1, len(words), 8))


@dataclass(frozen=True)
class Address:
    vat: int
    branch: int


@dataclass(frozen=True)
class Operation:
    issuer: Address
    serial: int
    argument: object
    result: object

    @property
    def method(self):
        return _pair(self.issuer.vat, _pair(self.issuer.branch, self.serial))

    def words(self):
        return (1, self.issuer.vat, self.issuer.branch, self.serial,
                *_type_words(self.argument), *_type_words(self.result))


@dataclass(frozen=True)
class Binding:
    operation: Operation
    provider: Address
    epoch: int

    def words(self):
        return (2, self.provider.vat, self.provider.branch, self.epoch, *self.operation.words())


def decode_export(words):
    """Decode a complete first-class typed name. Possession is checked by the receiving fabric."""
    data = iter(words)

    def word():
        try:
            return _nat(next(data))
        except StopIteration as error:
            raise Refused("incomplete scoped export") from error

    def typ():
        tag = word()
        if tag in (0, 1):
            return ("Nat", "Bool")[tag]
        if tag == 2:
            return ("Pair", typ(), typ())
        raise Refused("invalid type in scoped export")

    tag = word()
    site = None
    if tag == 2:
        site, epoch = Address(word(), word()), word()
        tag = word()
    if tag != 1:
        raise Refused("unknown scoped export")
    op = Operation(Address(word(), word()), word(), typ(), typ())
    end = object()
    if next(data, end) is not end:
        raise Refused("trailing words in scoped export")
    return Binding(op, site, epoch) if site is not None else op


@dataclass(frozen=True)
class Transit:
    sender: Address
    recipient: Address
    route: object
    cursor: int
    words: tuple


@dataclass(frozen=True)
class Invocation:
    binding: Binding
    question: tuple
    outward: Transit


@dataclass(frozen=True)
class CallReceipt:
    invocation: Invocation
    row: tuple
    returned: Transit
    children: tuple

    @property
    def binding(self):
        return self.invocation.binding

    @property
    def question(self):
        return self.invocation.question


@dataclass(frozen=True)
class Completion:
    value: object
    rows: tuple
    calls: tuple


@dataclass
class _Handler:
    binding: Binding
    code: OperationProgram
    argument: str
    values: dict
    operations: dict


class OperationFabric:
    """Separate vats share an ordered word-event fabric and a trusted name allocator."""

    def __init__(self, kernel, *, authorize, admission=host_admission, permit=lambda route: True):
        self.kernel = kernel
        self.authorize = authorize
        self.net = InteractionNet(permit, origin="operation-fabric", admission=admission)
        self.vats = {}
        self.declarations = set()
        self._channels = {}
        self._history = {}

    def vat(self, vat, branch=0):
        address = Address(_nat(vat), _nat(branch))
        if address not in self.vats:
            self.vats[address] = OperationVat(self, address)
        return self.vats[address]

    def _grant(self, action, sender, receiver, op, binding=None):
        if self.authorize(action, sender, receiver, op, binding) is not True:
            raise Refused(f"the receiving policy refused {action}")

    def _live(self, op):
        if op not in self.declarations:
            raise Refused("operation declaration is out of scope")

    def _resolve(self, binding):
        if not isinstance(binding, Binding):
            raise Refused("perform needs a scoped handler binding")
        self._live(binding.operation)
        provider = self.vats.get(binding.provider)
        installed = provider.handlers.get(binding.operation) if provider is not None else None
        if installed is None or installed.binding != binding:
            raise Refused("the handler generation is no longer current")
        return installed

    def _deliver(self, sender, receiver, kind, words):
        # A directed link has its own ordered event source and receiving subscription.
        key = sender, receiver, kind
        if key not in self._channels:
            label = f"{sender.vat}/{sender.branch}/{receiver.vat}/{receiver.branch}/{kind}"
            src, inbox = "out/" + label, "in/" + label
            self.net.source(src, "words", mode="event")
            self.net.node(inbox, "react", kind="words")
            route = self.net.connect(src, inbox)
            self._channels[key] = src, route
        src, route = self._channels[key]
        self.net.publish(src, words)
        deliveries = []
        self.net.advance(delivered=deliveries)
        if len(deliveries) != 1 or deliveries[0].route != route or deliveries[0].value != tuple(words):
            raise Refused("the receiving route refused the operation message")
        event = deliveries[0]
        return Transit(sender, receiver, event.route, event.cursor, event.value)

    def transfer(self, sender, receiver, handle):
        """Transmit a first-class typed declaration or handler address to another vat."""
        if sender.fabric is not self or receiver.fabric is not self or handle not in sender.known:
            raise Refused("the sender does not hold this scoped export")
        op = handle.operation if isinstance(handle, Binding) else handle
        self._live(op)
        if isinstance(handle, Binding):
            self._resolve(handle)
        self._grant("export", sender.address, receiver.address, op, handle if isinstance(handle, Binding) else None)
        sent = self._deliver(sender.address, receiver.address, "export", handle.words())
        received = decode_export(sent.words)
        if received != handle:
            raise Refused("the delivered export disagrees with the issuing name")
        receiver.known.add(received)
        receiver.imports.append(sent)
        return received

    def transfer_evidence(self, sender, receiver, rows):
        rows = tuple(tuple(row) for row in rows)
        if sender.fabric is not self or receiver.fabric is not self or any(r not in sender.evidence for r in rows):
            raise Refused("the sending vat does not hold this evidence")
        for row in rows:
            bound = self._history[row].binding
            self._grant("evidence", sender.address, receiver.address, bound.operation, bound)
        sent = self._deliver(sender.address, receiver.address, "evidence", _row_packet((), rows))
        admitted = _read_rows(sent.words, 0)
        receiver.evidence.update(admitted)
        receiver.imports.append(sent)
        return admitted


class OperationVat:
    def __init__(self, fabric, address):
        self.fabric, self.address = fabric, address
        self.known, self.imports, self.handlers, self.evidence = set(), [], {}, set()
        self.evaluations = []
        self._declarations = self._epoch = self._next_call = 0

    def _check_environment(self, code, values, operations):
        if set(values) != set(code.input_types) or set(operations) != set(code.operation_types):
            raise Refused("source input or operation environment has the wrong domains")
        for k, binding in operations.items():
            if not isinstance(binding, Binding) or binding not in self.known:
                raise Refused("a lexical operation lacks an imported binding")
            if code.operation_types[k] != (binding.operation.argument, binding.operation.result):
                raise Refused("a lexical operation disagrees with its parameter/reply type")
        for k, value in values.items():
            encode_value(code.input_types[k], value)

    def evaluate(self, source, *, operations=None, values=None, evidence=()):
        """Lexical let-declaration/installation and export over ordinary resident bodies."""
        names = dict(operations or {})
        values = dict(values or {})
        prior = tuple(evidence)
        while isinstance(source, dict) and len(source) == 1:
            primitive, node = next(iter(source.items()))
            if primitive == "return" and isinstance(node, str) and node in values:
                return values[node]
            if primitive in ("export", "withdraw"):
                if not isinstance(node, str) or node not in names or names[node] not in self.known:
                    raise Refused("cannot export or withdraw an unknown name")
                value = names[node]
                if primitive == "export":
                    return value
                if isinstance(value, Binding):
                    self.fabric._resolve(value)
                    if value.provider != self.address:
                        raise Refused("only the owning vat may withdraw a handler")
                    del self.handlers[value.operation]
                else:
                    if value.issuer != self.address:
                        raise Refused("only the issuer may withdraw a declaration")
                    self.fabric.declarations.discard(value)
                return None
            if not isinstance(node, dict):
                raise Refused("a resident form requires named fields")
            if primitive == "if" and set(node) == {"test", "then", "else"}:
                condition = values.get(node["test"])
                if type(condition) is not bool:
                    raise Refused("a scoped branch requires a resident Boolean")
                source = node["then"] if condition else node["else"]
                continue
            if primitive == "run" and set(node) == {"program", "inputs", "operations", "bind", "then"}:
                if not isinstance(node["bind"], str) or not node["bind"]:
                    raise Refused("a computation needs a lexical result name")
                program = OperationProgram.from_source(node["program"])
                try:
                    inputs = {k: values[v] for k, v in node["inputs"].items()}
                    ops = {k: names[v] for k, v in node["operations"].items()}
                except (AttributeError, KeyError, TypeError) as error:
                    raise Refused("the resident computation refers to an unbound value or operation") from error
                computed = self.execute(program, values=inputs, operations=ops, evidence=prior)
                self.evaluations.append(computed)
                values[node["bind"]] = computed.value
                prior = computed.rows
            elif primitive == "declare" and set(node) == {"argument", "reply", "bind", "then"}:
                binding_name = node["bind"]
                if not isinstance(binding_name, str) or not binding_name:
                    raise Refused("a declaration needs a lexical name")
                op = Operation(self.address, self._declarations, value_type(node["argument"]), value_type(node["reply"]))
                self.fabric._grant("declare", self.address, self.address, op)
                self._declarations += 1
                self.fabric.declarations.add(op)
                self.known.add(op)
                names[binding_name] = op
            elif primitive == "install" and set(node) == {"op", "handler", "argument", "as", "then"}:
                op, arg = names.get(node["op"]), node["argument"]
                if not isinstance(op, Operation) or op not in self.known:
                    raise Refused("installation needs an imported operation declaration")
                if not isinstance(node["as"], str) or not node["as"]:
                    raise Refused("an installed handler needs a lexical name")
                self.fabric._live(op)
                code = OperationProgram.from_source(node["handler"])
                if code.input_types.get(arg) != op.argument or code.result_type != op.result:
                    raise Refused("handler argument or result disagrees with the declaration")
                links = {k: names[k] for k in code.operation_types if k in names}
                captured = {k: values[k] for k in code.input_types if k != arg and k in values}
                if set(code.input_types) - {arg} != set(captured):
                    raise Refused("the installed handler needs all lexical value captures")
                captured = {k: freeze_value(code.input_types[k], v) for k, v in captured.items()}
                if (set(links) != set(code.operation_types) or
                        any(not isinstance(b, Binding) or b not in self.known
                            or code.operation_types[k] != (b.operation.argument, b.operation.result)
                            for k, b in links.items())):
                    raise Refused("handler's captured operation is absent or has a different type")
                bound = Binding(op, self.address, self._epoch)
                self.fabric._grant("install", op.issuer, self.address, op, bound)
                self._epoch += 1
                self.handlers[op] = _Handler(bound, code, arg, captured, links)
                self.known.add(bound)
                names[node["as"]] = bound
            else:
                raise Refused("unknown scoped operation form")
            source = node["then"]
        raise Refused("malformed scoped resident")

    def start(self, program, *, values=None, operations=None, evidence=()):
        values, operations = dict(values or {}), dict(operations or {})
        self._check_environment(program, values, operations)
        prior = tuple(tuple(row) for row in evidence)
        if any(row not in self.evidence for row in prior):
            raise Refused("the supplied evidence is not held by this vat")
        values = {k: freeze_value(program.input_types[k], v) for k, v in values.items()}
        return Session(_Frame(self, program, values, operations, prior))

    def execute(self, program, **environment):
        session = self.start(program, **environment)
        while session.done is None:
            session.step()
        return session.done


@dataclass
class _Frame:
    vat: OperationVat
    code: OperationProgram
    values: dict
    operations: dict
    initial: tuple
    via: Invocation | None = None
    answers: list = field(default_factory=list)
    children: list = field(default_factory=list)


class Session:
    """One explicit stack of suspended typed demands. Each step crosses at most one call boundary."""

    def __init__(self, root):
        self.frames = [root]
        self.journal = list(root.initial)
        self.done = None

        # The source and checked reply history remain sufficient to reopen a frame.
        self._cursors = {}

    def _observe(self, frame):
        key, count = id(frame), len(frame.answers)
        cached = self._cursors.get(key)
        kernel = frame.vat.fabric.kernel
        if cached is None or cached[0] is not frame or count < cached[1]:
            state = frame.code.cursor(kernel, frame.values, frame.answers, evidence=frame.initial)
        else:
            _, previous, state = cached
            for accepted in frame.answers[previous:]:
                if not isinstance(state, OperationCursor):
                    raise Refused("received a reply after a terminal operation observation")
                state = state.resume(kernel, accepted)
        self._cursors[key] = frame, count, state
        return state.call if isinstance(state, OperationCursor) else state

    def step(self):
        if self.done is not None:
            return self.done
        frame = self.frames[-1]
        vat = frame.vat
        fabric = vat.fabric
        for suspended in self.frames[1:]:
            via = suspended.via
            fabric._resolve(via.binding)
            fabric._grant("call", via.outward.sender, via.binding.provider, via.binding.operation, via.binding)
        observation = self._observe(frame)
        if isinstance(observation, OperationCall):
            binding = frame.operations[observation.operation]
            handler = fabric._resolve(binding)
            op = binding.operation
            fabric._grant("call", vat.address, binding.provider, op, binding)
            encoded_arg = encode_value(op.argument, observation.argument)
            question = (vat.address.vat, vat.address.branch, vat._next_call, binding.provider.vat,
                        _pair(binding.provider.branch, binding.epoch), op.method, encoded_arg)
            inherited = tuple(self.journal)
            for row in inherited:
                old = fabric._history[row].binding
                fabric._grant("evidence", vat.address, binding.provider, old.operation, old)
            # Reserve the addressed occurrence only once the evidence can be sent.
            vat._next_call += 1
            out = fabric._deliver(vat.address, binding.provider, "call", _row_packet(question, inherited))
            via = Invocation(binding, question, out)
            inputs = dict(handler.values, **{handler.argument: decode_value(op.argument, out.words[6])})
            provider = fabric.vats[binding.provider]
            admitted = _read_rows(out.words, 7)
            provider.evidence.update(admitted)
            self.frames.append(_Frame(provider, handler.code, inputs, handler.operations, admitted, via))
            return via
        if not isinstance(observation, OperationReturn):
            raise Refused("unknown resident observation")
        if frame.via is None:
            self.done = Completion(observation.value, tuple(self.journal), tuple(frame.children))
            self._cursors.clear()
            return self.done
        parent = self.frames[-2]
        via = frame.via
        op = via.binding.operation
        fabric._grant("return", vat.address, parent.vat.address, op, via.binding)
        row = (*via.question, encode_value(op.result, observation.value))
        nested = tuple(self.journal[len(frame.initial):])
        for old_row in nested:
            old = fabric._history[old_row].binding
            fabric._grant("evidence", vat.address, parent.vat.address, old.operation, old)
        home = fabric._deliver(vat.address, parent.vat.address, "return", _row_packet(row, nested))
        row = tuple(home.words[:8])
        enclosed = _read_rows(home.words, 8)
        if not fabric.kernel.admits(via.question, row):
            raise Refused("the resident returned an answer outside the saved request")
        fabric._resolve(via.binding)
        receipt = CallReceipt(via, row, home, tuple(frame.children))
        parent.children.append(receipt)
        self.journal.append(row)
        parent.answers.append(OperationAnswer(decode_value(op.result, row[-1]), (*enclosed, row)))
        self.frames.pop()
        del self._cursors[id(frame)]
        fabric._history[row] = receipt
        vat.evidence.add(row)
        parent.vat.evidence.update((*enclosed, row))
        return receipt
