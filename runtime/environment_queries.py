"""Repair portable derivations of pure, typed resident queries at one receiving cut.

Each invocation names an installed definition and its typed argument. A consumer
sees its suppliers' declared values. The archive retains the actual (possibly
shared) derivations. Current primitive answers come exclusively from the receiver.
"""
from dataclasses import dataclass
from hashlib import sha256
from types import MappingProxyType

from calculus.notation import fields, nat, sequence
from . import json_words
from .capsule_store import digest
from .operation_program import OperationCursor, OperationProgram, freeze_value, value_type
from .vat import Refused


def _name(x):
    if not isinstance(x, str) or not x:
        raise Refused("a query requires a nonempty name")
    return x


def _reads_ambient(body):
    if isinstance(body, list):
        return any(map(_reads_ambient, body))
    if isinstance(body, dict):
        return (any(op in body for op in ("field", "evidence", "receipt", "warrant"))
                or any(map(_reads_ambient, body.values())))
    return False


@dataclass(frozen=True)
class LeafAnswer:
    """A current primitive answer and its issuer-selected public origin words."""
    value: object
    origin: tuple


@dataclass(frozen=True)
class Derivation:
    address: tuple
    value: object
    calls: tuple
    cursors: tuple
    origin: tuple
    statement: int | None
    proof: int | None


def _reference(encoded):
    return int.from_bytes(sha256(encoded.encode("utf-8")).digest(), "big")


class _Judgments:
    """Reject observed hash collisions within one admitted and one receiving graph."""

    def __init__(self, previous):
        self.previous = previous
        self.current = {}

    def register(self, body):
        encoded = json_words.dumps(body, sort_keys=True)
        ref = _reference(encoded)
        if self.current.setdefault(ref, encoded) != encoded or self.previous.get(ref, encoded) != encoded:
            raise Refused("one query citation addresses two different judgments")
        return ref


class QueryImage:
    """A locally elaborated derivation. A missing value parks its exact caller stack."""

    def __init__(self, network, root, nodes, reused, judgments):
        self.network = network
        self.root = root
        self.nodes = MappingProxyType(nodes)
        self.reused = MappingProxyType(reused)
        self._judgments = MappingProxyType(judgments)

    @property
    def value(self):
        return self.nodes[self.root].value

    @property
    def root_citations(self):
        node = self.nodes[self.root]
        return node.statement, node.proof

    @property
    def reuse_rows(self):
        return [[name, arg, count] for (name, arg), count in self.reused.items()]

    @property
    def pending(self):
        address, stack = self.root, []
        while self.nodes[address].value is None:
            stack.append(address)
            if not self.nodes[address].calls:
                break
            address = self.nodes[address].calls[-1]
        return tuple(stack)

    def resolve(self, reference):
        """Read the statement or proof spine named by a locally available citation."""
        nat(reference)
        if reference not in self._judgments:
            raise Refused("no such closed query statement or derivation in this image")
        return json_words.loads(self._judgments[reference])

    def archive(self):
        positions = {address: i for i, address in enumerate(self.nodes)}
        return {"format": "environment-query/1", "source": self.network.source(),
                "nodes": [{"name": name, "input": argument, "value": node.value,
                           "calls": [positions[key] for key in node.calls],
                           **({"origin": list(node.origin)} if node.origin else {})}
                          for (name, argument), node in self.nodes.items()]}

    def concluded_primitives(self):
        """Each reached and paid leaf once, including leaves of a suspended call."""
        for (name, argument), node in self.nodes.items():
            if name in self.network.leaves and node.proof is not None:
                yield name, argument, node.value, node.proof, node.origin

    def repair(self, read):
        """Reacquire at a single receiving snapshot, which may withhold reads."""
        return self.network._evaluate(self.root, read, self.nodes, self._judgments)


class QueryNetwork:
    """A finite, acyclic environment of unary OperationPrograms and typed leaves."""

    def __init__(self, kernel, leaves, programs):
        self.kernel = kernel
        signatures, residents, citations = {}, {}, {}
        if not isinstance(leaves, dict):
            raise Refused("expected named primitive query signatures")
        primitive = {}
        for name, sig in leaves.items():
            arg, result = sequence(sig, "primitive query signature", 2)
            signatures[_name(name)] = value_type(arg), value_type(result)
            primitive[name] = signatures[name]
        declarations = []
        for name, body in (sequence(row, "query declaration", 2)
                           for row in sequence(programs, "ordered query declarations")):
            if _name(name) in signatures:
                raise Refused("environment query name already installed")
            if isinstance(body, dict) and "cite" in body:
                fields(body, ["cite", "observe"])
                target, projection = _name(body["cite"]), body["observe"]
                if target not in signatures or projection not in ("statement", "proof"):
                    raise Refused("a citation must select a statement or proof of an earlier query")
                arg, result = signatures[target]
                signatures[name] = arg, ("Pair", result, "Nat")
                citations[name] = target, projection
                declarations.append([name, {"cite": target, "observe": projection}])
                continue
            program = OperationProgram.from_source(body)
            if len(program.input_types) != 1 or _reads_ambient(body["body"]):
                raise Refused("an environment query takes one argument and observes declared reply values")
            for called, signature in program.operation_types.items():
                if signatures.get(called) != signature:
                    raise Refused("an imported query must match an earlier declaration")
            parameter, arg = next(iter(program.input_types.items()))
            signatures[name] = arg, program.result_type
            residents[name] = parameter, program
            declarations.append([name, program.source()])
        self.signatures = MappingProxyType(signatures)
        self.programs = MappingProxyType(residents)
        self.citations = MappingProxyType(citations)
        self.leaves = frozenset(primitive)
        self._source = json_words.dumps({"leaves": primitive, "programs": declarations}, sort_keys=True)
        self.source_id = digest(self.source())

    @classmethod
    def from_source(cls, kernel, source):
        fields(source, ["leaves", "programs"])
        return cls(kernel, source["leaves"], source["programs"])

    def source(self):
        return json_words.loads(self._source)

    def address(self, name, argument):
        if _name(name) not in self.signatures:
            raise Refused("query is outside this environment")
        arg, _ = self.signatures[name]
        return name, freeze_value(arg, argument)

    def _statement(self, address, value):
        name, argument = address
        return {"kind": "query-statement/1", "source": self.source_id, "query": name,
                "argument": argument, "type": self.signatures[name][1], "value": value}

    @staticmethod
    def _proof(statement, calls, origin, nodes):
        return {"kind": "query-derivation/1", "conclusion": statement, "origin": origin,
                "premises": [nodes[child].proof for child in calls]}

    def _node(self, address, value, calls, cursors, origin, nodes, judgments):
        statement = proof = None
        if value is not None:
            statement = judgments.register(self._statement(address, value))
            proof = judgments.register(self._proof(statement, calls, origin, nodes))
        return Derivation(address, value, tuple(calls), tuple(cursors), origin, statement, proof)

    def _cited(self, name, supplied):
        if supplied.value is None:
            return None
        _, projection = self.citations[name]
        ref = supplied.statement if projection == "statement" else supplied.proof
        return supplied.value, ref

    def _enter(self, address):
        name, argument = address
        parameter, program = self.programs[name]
        return program.cursor(self.kernel, {parameter: argument})

    def start(self, name, argument, read):
        return self._evaluate(self.address(name, argument), read, {}, {})

    def _evaluate(self, root, read, previous, prior_judgments):
        nodes, reused = {}, {}
        judgments = _Judgments(prior_judgments)

        def evaluate_node(address):
            name, argument = address
            if name in self.leaves:
                answer = read(name, argument)
                origin = ()
                if isinstance(answer, LeafAnswer):
                    if answer.value is None:
                        raise Refused("withheld primitive evidence cannot carry a citation")
                    origin = tuple(nat(n) for n in answer.origin)
                    answer = answer.value
                value = None if answer is None else freeze_value(self.signatures[name][1], answer)
                node = self._node(address, value, (), (), origin, nodes, judgments)
            elif name in self.citations:
                child = self.citations[name][0], argument
                value = self._cited(name, (yield child))
                node = self._node(address, value, [child], (), (), nodes, judgments)
            else:
                old = previous.get(address)
                cursor = old.cursors[0] if old is not None else self._enter(address)
                calls, cursors = [], [cursor]
                prefix = 0
                while isinstance(cursor, OperationCursor):
                    child = self.address(cursor.call.operation, cursor.call.argument)
                    calls.append(child)
                    supplied = yield child
                    if supplied.value is None:
                        break
                    if (old is not None and prefix + 1 < len(old.cursors)
                            and old.calls[prefix] == child and previous[child].value == supplied.value):
                        prefix += 1
                        cursor = old.cursors[prefix]
                    else:
                        old = None
                        cursor = cursor.resume(self.kernel, supplied.value)
                    cursors.append(cursor)
                value = None if isinstance(cursor, OperationCursor) else cursor.value
                node = self._node(address, value, calls, cursors, (), nodes, judgments)
                reused[address] = prefix
            return node

        # Definitions can be deep. Each suspended generator owns precisely
        # one call frame and asks for its next dependency on demand.
        stack = [(root, evaluate_node(root))]
        supplied = None
        while stack:
            address, frame = stack[-1]
            try:
                child = frame.send(supplied)
            except StopIteration as returned:
                supplied = nodes[address] = returned.value
                stack.pop()
            else:
                supplied = nodes.get(child)
                if supplied is None:
                    stack.append((child, evaluate_node(child)))
        return QueryImage(self, root, nodes, reused, judgments.current)

    def open(self, archive):
        """Recheck typed source and every control edge without consulting any live leaf.

        A successful opening establishes what follows from the archived leaf
        statements. Call repair(read) to establish the result at a receiving cut.
        """
        fields(archive, ["format", "source", "nodes"])
        if (archive["format"] != "environment-query/1"
                or json_words.dumps(archive["source"], sort_keys=True) != self._source):
            raise Refused("query archive differs from the receiving source")
        nodes, order, referenced = {}, [], set()
        judgments = _Judgments({})
        for record in sequence(archive["nodes"], "query derivation nodes"):
            fields(record, ["name", "input", "value", "calls"], ["origin"])
            address = self.address(record["name"], record["input"])
            name = address[0]
            if address in nodes:
                raise Refused("two derivations for a single query at this cut")
            arg_value = record["value"]
            value = None if arg_value is None else freeze_value(self.signatures[name][1], arg_value)
            calls = []
            for i in sequence(record["calls"], "earlier query references"):
                if nat(i) >= len(order):
                    raise Refused("query dependency must precede its consumer")
                calls.append(order[i])
            origin = tuple(nat(n) for n in sequence(record.get("origin", []), "primitive publication"))
            if origin and (name not in self.leaves or value is None):
                raise Refused("only a concluded primitive can have an origin")
            cursors = []
            if name in self.programs:
                cursor = self._enter(address)
                cursors.append(cursor)
                waiting = False
                for child in calls:
                    if (waiting or not isinstance(cursor, OperationCursor)
                            or self.address(cursor.call.operation, cursor.call.argument) != child):
                        raise Refused("archived supplier differs from the actual pending call")
                    supplied = nodes[child]
                    if supplied.value is None:
                        waiting = True
                    else:
                        cursor = cursor.resume(self.kernel, supplied.value)
                        cursors.append(cursor)
                if waiting:
                    if value is not None:
                        raise Refused("pending evidence cannot support a completed result")
                elif isinstance(cursor, OperationCursor) or cursor.value != value:
                    raise Refused("query result differs from native evaluation")
            elif name in self.citations:
                target, _ = self.citations[name]
                if calls != [(target, address[1])] or self._cited(name, nodes[calls[0]]) != value:
                    raise Refused("citation differs from its checked supplier")
            elif calls:
                raise Refused("a primitive query cannot depend on other archive entries")
            nodes[address] = self._node(address, value, calls, cursors, origin, nodes, judgments)
            referenced.update(calls)
            order.append(address)
        if not order or len(referenced) != len(order) - 1:
            raise Refused("query image must contain exactly one rooted computation")
        return QueryImage(self, order[-1], nodes, {}, judgments.current)
