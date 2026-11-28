"""Explicit finite stages of a mutually recursive environment of value and evidence queries.

A source body is a unary OperationProgram or a citation of a completed call.
At stage zero every recursive call is unknown. At stage n+1 each body runs
with recursive imports at stage n and
primitive imports at the current immutable cut. A completed execution therefore
witnesses a finite approximant in derivedQueryFixedPointTheory.
"""
from dataclasses import dataclass
from types import MappingProxyType

from calculus.notation import fields, nat, sequence
from .capsule_store import digest
from .environment_queries import LeafAnswer, QueryNetwork
from .operation_program import OperationProgram, freeze_value
from .vat import Refused


def _ranked(distance, name):
    return f"{distance}:{name}"


@dataclass(frozen=True)
class _Citation:
    target: str
    observe: str

    def source(self):
        return {"cite": self.target, "observe": self.observe}


class _RecursiveStage(QueryNetwork):
    """The physical graph is ranked. Its judgments name the original admitted module."""

    def __init__(self, kernel, leaves, programs, original):
        self.original = original
        super().__init__(kernel, leaves, programs)

    def _statement(self, address, value):
        statement = super()._statement(address, value)
        statement.update(source=self.original, query=_logical(address)[0])
        return statement


def _qualify(program, called_name):
    """Rename exactly the lexical operation imports. Parameters and binders stay local."""
    if isinstance(program, _Citation):
        return {"cite": called_name(program.target), "observe": program.observe}
    source = program.source()
    source["operations"] = {called_name(name): sig for name, sig in source["operations"].items()}
    todo = [source["body"]]
    while todo:
        body = todo.pop()
        if "if" in body:
            todo.extend(body["if"][1:])
        elif "perform" in body:
            call = body["perform"]
            call["op"] = called_name(call["op"])
            todo.append(call["then"])
    return source


def _logical(address):
    return address[0].split(":", 1)[1], address[1]


def _guard(read):
    def current(name, argument):
        tag, original = name.split(":", 1)
        return read(original, argument) if tag == "p" else None
    return current


class RecursiveEnvironment:
    """An admitted simultaneous equation system. Every run chooses its own natural stage."""

    def __init__(self, kernel, source):
        fields(source, ["leaves", "programs"])
        self.kernel = kernel
        primitives = QueryNetwork(kernel, source["leaves"], [])
        self.leaves = primitives.leaves
        signatures = dict(primitives.signatures)
        residents = {}
        for row in sequence(source["programs"], "simultaneous query declarations"):
            name, body = sequence(row, "query definition", 2)
            if not isinstance(name, str) or not name.strip() or name in signatures or name in residents:
                raise Refused("expected a fresh recursive query name")
            if isinstance(body, dict) and "cite" in body:
                fields(body, ["cite", "observe"])
                if (not isinstance(body["cite"], str) or not body["cite"].strip()
                        or body["observe"] not in ("statement", "proof")):
                    raise Refused("a query citation must select a named statement or proof")
                residents[name] = _Citation(body["cite"], body["observe"])
                continue
            program = OperationProgram.from_source(body)
            if len(program.input_types) != 1:
                raise Refused("a recursive environment query takes one argument")
            signatures[name] = next(iter(program.input_types.values())), program.result_type
            residents[name] = program
        # Bodies declare an independent result carrier. A citation adds one pair
        # layer to its target; a cycle of only citations would need an infinite type.
        for name in residents:
            trail, visited = [], set()
            target = name
            while target not in signatures:
                if target not in residents or target in visited:
                    raise Refused("recursive citation lacks a finite declared target type")
                trail.append(target)
                visited.add(target)
                target = residents[target].target
            for alias in reversed(trail):
                argument, result = signatures[residents[alias].target]
                signatures[alias] = argument, ("Pair", result, "Nat")
        self.programs = MappingProxyType(residents)
        self.signatures = MappingProxyType(signatures)
        self.source_id = digest(self.source())
        # Admit the entire family even if its first client asks for stage zero.
        # QueryNetwork checks every import, branch, type, and ambient operand.
        self._first_stage = self._unfold(1)

    def source(self):
        return {"leaves": {name: list(self.signatures[name]) for name in self.leaves},
                "programs": [[name, p.source()] for name, p in self.programs.items()]}

    def address(self, name, argument):
        if not isinstance(name, str) or name not in self.signatures:
            raise Refused("unknown query in recursive environment")
        return name, freeze_value(self.signatures[name][0], argument)

    def _unfold(self, stage):
        leaves = {_ranked("p", name): list(self.signatures[name]) for name in self.leaves}
        leaves.update({_ranked(stage, name): list(self.signatures[name]) for name in self.programs})
        layers = []
        for distance in reversed(range(stage)):
            def imported(name):
                return _ranked("p" if name in self.leaves else distance + 1, name)
            for name, program in self.programs.items():
                layers.append([_ranked(distance, name), _qualify(program, imported)])
        return _RecursiveStage(self.kernel, leaves, layers, self.source_id)

    def _graph(self, stage):
        return self._first_stage if nat(stage) == 1 else self._unfold(stage)

    def start(self, name, argument, stage, read):
        if not isinstance(name, str) or name not in self.programs:
            raise Refused("a recursive image starts at a resident definition")
        graph = self._graph(stage)
        image = graph.start(_ranked(0, name), argument, _guard(read))
        return RecursiveImage(self, stage, image)

    def open(self, archive):
        """Recheck a portable conditional derivation against this admitted source."""
        fields(archive, ["format", "source", "stage", "nodes"])
        if archive["format"] != "recursive-environment/1" or archive["source"] != self.source_id:
            raise Refused("recursive image differs from admitted source")
        stage = nat(archive["stage"])
        graph = self._graph(stage)
        image = graph.open({"format": "environment-query/1", "source": graph.source(),
                            "nodes": archive["nodes"]})
        for (name, _), node in image.nodes.items():
            if name.startswith(f"{stage}:") and node.value is not None:
                raise Refused("an unfolding boundary cannot carry positive evidence")
        if not image.root[0].startswith("0:"):
            raise Refused("a recursive image must begin at the outermost unfolding")
        return RecursiveImage(self, stage, image)

    def open_certificate(self, certificate, *, max_stage=None):
        """Replay an unranked completed derivation at its own recursive call height.

        The primitive assumptions are carried by the certificate. Repair the
        resulting image to discharge them against a live receiving cut.
        """
        fields(certificate, ["format", "source", "root", "nodes"])
        if (certificate["format"] != "finite-query-derivation/1"
                or certificate["source"] != self.source_id):
            raise Refused("finite derivation differs from admitted source")
        if max_stage is not None:
            nat(max_stage)
        heights, addresses, referenced = [], [], set()
        leaves, bodies = {}, {}
        rows = sequence(certificate["nodes"], "finite query derivation")
        if not rows or nat(certificate["root"]) != len(rows) - 1:
            raise Refused("expected the concluded root in the last row")
        for row in rows:
            fields(row, ["name", "input", "value", "calls"], ["origin"])
            name, arg = key = self.address(row["name"], row["input"])
            value = freeze_value(self.signatures[name][1], row["value"])
            calls = sequence(row["calls"], "earlier query premises")
            if any(nat(i) >= len(heights) for i in calls):
                raise Refused("a finite derivation can only use preceding premises")
            origin = ()
            if name in self.leaves:
                if calls:
                    raise Refused("a primitive premise cannot depend on another proof")
                origin = tuple(nat(n) for n in sequence(row.get("origin"), "publication origin"))
                leaves[key] = LeafAnswer(value, origin)
                heights.append(0)
            else:
                if "origin" in row:
                    raise Refused("only a primitive premise carries a publication origin")
                heights.append(1 + max((heights[i] for i in calls), default=0))
            body = value, tuple(addresses[i] for i in calls), origin
            if bodies.setdefault(key, body) != body:
                raise Refused("one logical query has conflicting derivations at this cut")
            addresses.append(key)
            referenced.update(calls)
        if len(referenced) != len(rows) - 1:
            raise Refused("a finite derivation must be one rooted computation")
        if max_stage is not None and heights[-1] > max_stage:
            raise Refused("finite derivation exceeds the admitted unfolding stage")
        image = self.start(*addresses[-1], heights[-1], lambda op, arg: leaves.get((op, arg)))
        if image.value is None:
            raise Refused("finite derivation disagrees with ordered source evaluation")
        # Each logical call at this cut is deterministic. Its complete checked
        # body is independent of physical slot assignment or repeated storage.
        for address, node in image._image.nodes.items():
            expected = node.value, tuple(map(_logical, node.calls)), node.origin
            if bodies.get(_logical(address)) != expected:
                raise Refused("finite derivation disagrees with ordered source evaluation")
        return image


@dataclass(frozen=True)
class Frontier:
    kind: str
    stack: tuple


class RecursiveImage:
    def __init__(self, environment, stage, image):
        self.environment = environment
        self.stage = stage
        self._image = image

    @property
    def value(self):
        return self._image.value

    @property
    def root(self):
        return _logical(self._image.root)

    @property
    def pending(self):
        return tuple(map(_logical, self._image.pending))

    @property
    def root_citations(self):
        root = self._image.nodes[self._image.root]
        return root.statement, root.proof

    def resolve(self, reference):
        """Read a reached, closed judgment, including premises of a parked root."""
        return self._image.resolve(reference)

    @property
    def reuse_rows(self):
        return [[int(address[0].split(":", 1)[0]), *_logical(address), count]
                for address, count in self._image.reused.items()]

    @property
    def frontier(self):
        stack = self._image.pending
        if not stack:
            return None
        kind = "read" if stack[-1][0].startswith("p:") else "unfold"
        return Frontier(kind, tuple(map(_logical, stack)))

    @property
    def reused_replies(self):
        return sum(self._image.reused.values())

    def cursors(self, distance, name, argument):
        """Native lexical states after each consumed reply at a reached ranked definition."""
        name, arg = self.environment.address(name, argument)
        key = (_ranked(nat(distance), name), arg)
        if key not in self._image.nodes or name not in self.environment.programs:
            raise Refused("no such reached resident invocation")
        return self._image.nodes[key].cursors

    def archive(self):
        """Store the admitted source reference, explicit stage, and reached dependency DAG."""
        return {"format": "recursive-environment/1", "source": self.environment.source_id,
                "stage": self.stage, "nodes": self._image.archive()["nodes"]}

    def repair(self, read):
        return RecursiveImage(self.environment, self.stage, self._image.repair(_guard(read)))

    def deepen(self, stage, read):
        """Reauthorize at this cut, retaining native cursors at unchanged compiled bodies."""
        if nat(stage) <= self.stage:
            raise Refused("deepening requires a strictly greater stage")
        graph = self.environment._graph(stage)
        # Distance-indexed names make the old bodies and their lexical call sites
        # identical above the boundary. Statement and proof projections use the same
        # original module and actual ordered premises at every stage. Old boundary
        # cells were withheld, so no cursor consumed an answer from a dropped cell.
        boundary = f"{self.stage}:"
        previous = {k: v for k, v in self._image.nodes.items() if not k[0].startswith(boundary)}
        image = graph._evaluate(self._image.root, _guard(read), previous, self._image._judgments)
        return RecursiveImage(self.environment, stage, image)

    def certificate(self):
        """Rank-erased derivation at the admitted recursive source, in canonical postorder.

        Repeated calls retain ordered edges to the same premise. Address equality
        includes the source name and typed argument. Reopening and repairing the
        ranked archive establishes this view against a receiving cut.
        """
        if self.value is None:
            raise Refused("a suspended recursive query has no completed derivation")
        positions, nodes = {}, []
        finished = set()
        stack = [(self._image.root, False)]
        while stack:
            address, returning = stack.pop()
            if address in finished:
                continue
            node = self._image.nodes[address]
            if not returning and node.calls:
                stack.append((address, True))
                stack.extend((child, False) for child in reversed(node.calls))
                continue
            finished.add(address)
            name, argument = key = _logical(address)
            calls = [positions[_logical(child)] for child in node.calls]
            record = {"name": name, "input": argument, "value": node.value, "calls": calls}
            if name in self.environment.leaves:
                record["origin"] = list(node.origin)
            position = positions.get(key)
            if position is None:
                positions[key] = len(nodes)
                nodes.append(record)
            elif nodes[position] != record:
                raise Refused("different ranked derivations for one logical call at this cut")
        return {"format": "finite-query-derivation/1", "source": self.environment.source_id,
                "root": positions[_logical(self._image.root)], "nodes": nodes}

    def concluded_primitives(self):
        for name, arg, value, proof, origin in self._image.concluded_primitives():
            kind, alias = name.split(":", 1)
            if kind == "p":
                yield alias, arg, value, proof, origin

    def primitive_evidence(self):
        """Ordered primitive uses, including repeats, with their actual public origins."""
        if self.value is None:
            raise Refused("a suspended recursive query has no completed derivation")
        stack = [self._image.root]
        while stack:
            address = stack.pop()
            node = self._image.nodes[address]
            if address[0].startswith("p:"):
                yield (*_logical(address), node.value, node.origin)
            else:
                stack.extend(reversed(node.calls))
