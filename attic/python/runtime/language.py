"""Open resident programs over the statements returned by earlier asks.

An ask binds an addressed statement. An await-common binds a separately scoped
witness after its proof is checked. A custodian revalidates the witness reads
of a live turn before resolving them to natural literals for the CakeML worker.
An emitted membrane assigns one pin to each quoted ask. Its freeze indices
and live destination expressions use the emitter's statement and witness scopes.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
import os
from pathlib import Path
import subprocess


FIELDS = ("caller", "branch", "slot", "world", "root", "method", "arg", "answer")
EVENT_FIELDS = ("id", "time", "site", "group", "previous", "root", "method", "arg")
CASE_FIELDS = ("id", "existed", "candidate", "old_history", "new_history",
               "old_level", "new_level", "accepts")
OPERANDS = {
    "ask": ("world", "root", "method", "arg"),
    "await-common": ("world", "root", "anchor"),
    "put": ("key", "version", "value"),
    "stage": ("history", "level", "group", "key", "value"),
    "refoliate": ("target", "level", "rank"),
    "regraft": (),
}
OPERATORS = {"add": (2, 2), "eq": (2, 3), "if": (3, 4)}
INSTRUCTION_KEYS = {
    "ask": set(OPERANDS["ask"]),
    "await-common": {*OPERANDS["await-common"], "cite"},
    "put": {*OPERANDS["put"], "cite"},
    "emit": {"program", "bind", "cite"},
    "stage": {*OPERANDS["stage"], "quantifier", "cite"},
    "refoliate": {*OPERANDS["refoliate"], "cite"},
    "regraft": set(),
}


def expression_fields(kind, args):
    """Mutable container and expression keys in this instruction's own scope."""
    if kind == "emit":
        return args["bind"], tuple(args["bind"])
    if kind == "stage" and "query" in args:
        return args, ("history", "level", "group", "key", "query")
    if kind == "refoliate" and "history" in args:
        return args, (*OPERANDS[kind], "history")
    if kind == "await-common" and "transport" in args:
        return args, (*OPERANDS[kind], "transport")
    if kind == "regraft" and "value" in args:
        return args, ("value",)
    return args, OPERANDS[kind]


def _natural(value):
    return type(value) is int and value >= 0


def _vector(value, size):
    return isinstance(value, (list, tuple)) and len(value) == size and all(_natural(x) for x in value)


def _one_form(source):
    if not isinstance(source, dict) or len(source) != 1:
        raise ValueError("expected a single source operator")
    return next(iter(source.items()))


def _param_name(name):
    return isinstance(name, str) and bool(name.strip())


@dataclass
class _WitnessRef:
    index: int


def resolve_witnesses(tape, witnesses):
    """Fill lexical witness literals without introducing statement rows."""
    return [witnesses[word.index] if isinstance(word, _WitnessRef) else word for word in tape]


@dataclass
class _Operand:
    source: object
    tape: list[int | _WitnessRef]
    params: set[str]
    reads: set[int]

    def resolve(self, witnesses):
        return resolve_witnesses(self.tape, witnesses)


def _operand(source, scope, witness_scope, bindings, *, event_scope=False, case_scope=False):
    tape, params, reads = [], set(), set()

    def visit(expr, subst):
        if _natural(expr):
            tape.extend((0, expr))
            return expr
        op, arg = _one_form(expr)
        if op == "param":
            if not _param_name(arg):
                raise ValueError("parameter names must be nonempty strings")
            if arg in subst:
                # Simultaneous substitution. Parameters in the inserted source
                # refer to its own open context, even if their names also occur in subst.
                return visit(subst[arg], {})
            params.add(arg)
            return {op: arg}
        if op == "field":
            if not isinstance(arg, list) or len(arg) != 2:
                raise ValueError("field requires a statement index and a field name")
            index, name = arg
            if not _natural(index) or (scope is not None and index >= scope):
                raise ValueError(f"statement index {index!r} is out of scope")
            if name not in FIELDS:
                raise ValueError(f"unknown statement field {name!r}")
            tape.extend((1, index, FIELDS.index(name)))
            reads.add(index)
            return {op: [index, name]}
        if op == "witness":
            if not _natural(arg) or (witness_scope is not None and arg >= witness_scope):
                raise ValueError(f"witness index {arg!r} is out of scope")
            # A proof-backed value can never masquerade as an eight-field
            # statement, or shift the event row used by a rank expression.
            tape.extend((0, _WitnessRef(arg)))
            return {op: arg}
        if op == "event":
            if not event_scope or arg not in EVENT_FIELDS:
                raise ValueError("event fields require a named event field in a rank expression")
            # The event is a distinct lexical binder, lowered into one extra
            # VM row. A literal statement index can never select that row.
            if scope is not None:
                tape.extend((1, scope, EVENT_FIELDS.index(arg)))
            return {op: arg}
        if op == "case":
            if not case_scope or arg not in CASE_FIELDS:
                raise ValueError("case fields require a named case field in a transport expression")
            if scope is not None:
                tape.extend((1, scope, CASE_FIELDS.index(arg)))
            return {op: arg}
        if op not in OPERATORS:
            raise ValueError(f"unknown expression operator {op!r}")
        arity, instruction = OPERATORS[op]
        if not isinstance(arg, list) or len(arg) != arity:
            raise ValueError(f"{op} requires {arity} operands")
        children = [visit(child, subst) for child in arg]
        tape.append(instruction)
        return {op: children}

    return _Operand(visit(source, bindings), tape, params, reads)


@dataclass
class _MembranePin:
    kind: str
    target: int | str | dict[str, _Operand]

    def operands(self):
        return self.target.values() if self.kind == "live" else ()

    def render(self, read):
        if self.kind == "live":
            return {"live": {name: read(expr) for name, expr in self.target.items()}}
        return {self.kind: self.target}


def _compile_membrane(policy, ask_count, scope, witness_scope, bindings, *, ground=False):
    if not isinstance(policy, list) or len(policy) != ask_count:
        raise ValueError("membrane requires one pin for each ask in the emitted program")
    pins = []
    for entry in policy:
        kind, target = _one_form(entry)
        if kind == "freeze":
            if not _natural(target) or (scope is not None and target >= scope):
                raise ValueError("freeze requires an outer statement index in scope")
        elif kind == "hole":
            if not _param_name(target):
                raise ValueError("a membrane hole needs a nonempty name")
        elif kind == "live":
            if not isinstance(target, dict) or target.keys() != {"world", "channel"}:
                raise ValueError("a live membrane pin requires world and channel")
            if ground and not all(_natural(value) for value in target.values()):
                raise ValueError("a published live pin needs a natural world and channel")
            target = {name: _operand(target[name], scope, witness_scope, bindings)
                      for name in ("world", "channel")}
        else:
            raise ValueError(f"unknown membrane pin {kind!r}")
        pins.append(_MembranePin(kind, target))
    return pins


def validate_form_membrane(policy, program):
    """An emitted form carries ground destinations and publisher-relative freeze indices."""
    _compile_membrane(policy, sum("ask" in step for step in program), None, 0, {}, ground=True)


@dataclass
class _Instruction:
    kind: str
    args: dict[str, _Operand]
    citations: list[int] | None
    scope: int
    witness_scope: int
    template: list[_Instruction] | None
    quantifier: str | None
    view: str | None
    membrane: list[_MembranePin] | None

    def operands(self):
        yield from self.args.values()
        for pin in self.membrane or ():
            yield from pin.operands()

    def reads(self):
        used = {index for operand in self.operands() for index in operand.reads}
        used.update(pin.target for pin in self.membrane or () if pin.kind == "freeze")
        return used

    def source(self):
        args = {name: expr.source for name, expr in self.args.items()}
        if self.kind == "emit":
            emit = {"program": [step.source() for step in self.template],
                    "bind": args, "cite": self.citations.copy()}
            if self.membrane is not None:
                emit["membrane"] = [pin.render(lambda expr: expr.source) for pin in self.membrane]
            return {"emit": emit}
        if self.quantifier is not None:
            args["quantifier"] = self.quantifier
        if self.view is not None:
            args["view"] = self.view
        if self.citations is not None:
            args["cite"] = self.citations.copy()
        return {self.kind: args}


def _compile(program, bindings):
    if not isinstance(program, list):
        raise ValueError("a resident program is an instruction list")
    if not isinstance(bindings, dict) or any(not _param_name(k) for k in bindings):
        raise ValueError("bindings must map parameter names to expressions")
    for expr in bindings.values():
        # Check syntax even for unused bindings. A used binding is also checked
        # against the precise statement scope at *each* of its occurrence sites.
        _operand(expr, None, None, {}, event_scope=True, case_scope=True)
    instructions, scope, witness_scope = [], 0, 0
    for pc, raw in enumerate(program):
        op, obj = _one_form(raw)
        if op not in INSTRUCTION_KEYS or not isinstance(obj, dict):
            raise ValueError(f"invalid resident instruction {op!r}")
        expected = INSTRUCTION_KEYS[op]
        if op == "stage" and "query" in obj:
            expected = (expected - {"value"}) | {"query"}
        optional = {"refoliate": {"history"}, "stage": {"view"}, "await-common": {"transport"},
                    "regraft": {"value", "cite"}, "emit": {"membrane"}}.get(op, set())
        if not expected <= obj.keys() <= (expected | optional):
            raise ValueError(f"{op} requires {', '.join(sorted(expected))}")
        quantifier = obj.get("quantifier")
        if op == "stage" and quantifier not in ("all", "any"):
            raise ValueError("stage quantifier must be all or any")
        if "view" in obj and obj["view"] not in ("cut", "leaf"):
            raise ValueError("stage view must be cut or leaf")
        template = None
        if op == "emit":
            if pc != len(program) - 1:
                raise ValueError("emit must end the resident program")
            if not isinstance(obj["bind"], dict) or any(not _param_name(k) for k in obj["bind"]):
                raise ValueError("emit bindings must map parameter names to expressions")
            # Crossing a quote starts both the row context and the parameter context afresh.
            template = _compile(obj["program"], {})
            names = {name for step in template for expr in step.operands() for name in expr.params}
            if not set(obj["bind"]).issubset(names):
                raise ValueError("emit binding must name a parameter of its template")
        container, keys = expression_fields(op, obj)
        args = {name: _operand(container[name], scope, witness_scope, bindings,
                               event_scope=(op == "refoliate" and name == "rank"),
                               case_scope=(op == "await-common" and name == "transport"))
                for name in keys}
        citations = obj.get("cite", [])
        if not isinstance(citations, list) or any(not _natural(i) or i >= scope for i in citations):
            raise ValueError("citation index out of scope")
        if len(set(citations)) != len(citations):
            raise ValueError("duplicate citation")
        membrane = None
        if op == "emit" and "membrane" in obj:
            membrane = _compile_membrane(obj["membrane"], sum(s.kind == "ask" for s in template),
                                         scope, witness_scope, bindings)
        step = _Instruction(op, args, citations.copy() if "cite" in obj else None, scope,
                            witness_scope, template, quantifier, obj.get("view"), membrane)
        if "cite" in expected or op == "regraft":
            required = step.reads()
            if not required.issubset(citations):
                raise ValueError(f"{op} is missing citations {sorted(required.difference(citations))}")
        instructions.append(step)
        if op == "ask":
            scope += 1
        if op == "await-common":
            witness_scope += 1
    return instructions


def validate(program):
    """Check the entire open program, including the scopes of future uses."""
    _compile(program, {})


def instantiate(program, bindings):
    """Return a fresh source program after simultaneous expression substitution."""
    return [instruction.source() for instruction in _compile(program, bindings)]


def reads_at(program, pc):
    """Return the chronological indices that the current operands directly inspect."""
    instructions = _compile(program, {})
    if not _natural(pc) or pc >= len(instructions):
        raise ValueError("expected an instruction index")
    return sorted(instructions[pc].reads())


def _witness_reads(step):
    return sorted({word.index for expr in step.operands() for word in expr.tape
                   if isinstance(word, _WitnessRef)})


def witness_reads_at(program, pc):
    """Live proof binders to recheck before evaluating the current instruction."""
    instructions = _compile(program, {})
    if not _natural(pc) or pc > len(instructions):
        raise ValueError("program counter out of range")
    return [] if pc == len(instructions) else _witness_reads(instructions[pc])


def decimal_integer(text):
    """Parse the integer token exactly, including long replay clocks."""
    digits = text.removeprefix("-")
    if not digits.isascii() or not digits.isdigit():
        raise ValueError("expected a decimal integer")
    return int(Decimal(text))


def decimal_text(value):
    """Format an integer exactly without changing Python's decimal digit limit."""
    return str(Decimal(value)) if type(value) is int else str(value)


class NativeKernel:
    def __init__(self, executable=None):
        default = Path(__file__).resolve().parents[1] / "cake" / "vat-worker"
        self.executable = executable or os.environ.get("VAT_KERNEL", default)

    def packet(self, tokens, *, allow_empty=False):
        """Send one natural-list request. A worker can opt into empty-list replies."""
        request = " ".join(map(decimal_text, tokens)) + "\n"
        reply = subprocess.run([self.executable], input=request, text=True, capture_output=True)
        if reply.returncode:
            raise RuntimeError(f"CakeML worker exited {reply.returncode}: {reply.stderr.strip()}")
        if allow_empty and reply.stdout == "\n":
            return []
        fields = reply.stdout.split()
        if not fields or any(not word.isascii() or not word.isdigit() for word in fields):
            raise RuntimeError(f"invalid CakeML response {reply.stdout!r}")
        return [decimal_integer(word) for word in fields]

    def admits(self, question, row):
        """Bind a trusted return to its exact pending question; custody is checked by the host."""
        if not _vector(question, 7) or not _vector(row, 8):
            return False
        result = self.packet([7, *question, *row])
        if result == [1]:
            return True
        if result in ([0], [2]):
            return False
        raise RuntimeError(f"invalid CakeML admission response {result!r}")

    def evaluate(self, rows, flat_code):
        if not isinstance(rows, (list, tuple)) or any(not _vector(row, 8) for row in rows):
            raise ValueError("expected a chronological environment of statement rows")
        if not isinstance(flat_code, (list, tuple)) or any(not _natural(n) for n in flat_code):
            raise ValueError("invalid expression tape")
        packet = [8, len(rows)]
        for row in rows:
            packet.extend(row)
        result = self.packet([*packet, *flat_code])
        if len(result) == 2 and result[0] == 1:
            return result[1]
        if result in ([0], [2]):
            raise ValueError("expression rejected by the CakeML kernel")
        raise RuntimeError(f"invalid CakeML expression response {result!r}")


def transport_selection(kernel, rows, tape, old_claim, new_claim, candidate, *, archived_ids=None):
    """Evaluate the resident donor expression once per target premise.

    0 opens a hole. A positive result offers old event (result - 1).
    Only an archived premise bearing this target's event ID may discharge it.
    The "existed" binder describes the immediately preceding fiber, including
    when the archive still holds evidence from a fiber preceding that one.
    The receiving proof checker validates the full offer and certificate.
    """
    old_scope, new_scope = old_claim["scope"], new_claim["scope"]
    old_ids = {event for event, _ in old_claim["cases"]}
    donors = old_ids if archived_ids is None else set(archived_ids)
    selected = []
    for event, offers in new_claim["cases"]:
        existed = event in old_ids
        case = [event, int(existed), candidate, old_scope[4], new_scope[4],
                old_scope[6], new_scope[6], int(candidate in offers)]
        donor = kernel.evaluate([*rows, case], tape)
        if event in donors and donor == event + 1:
            selected.append(event)
    return selected


def plan(program, rows, pc, params, kernel, *, witnesses=()):
    """Plan one turn from a checkpoint. The caller commits turns and custody checks."""
    instructions = _compile(program, params)
    if not _natural(pc) or pc > len(instructions):
        raise ValueError("program counter out of range")
    if not isinstance(rows, (list, tuple)) or any(not _vector(row, 8) for row in rows):
        raise ValueError("invalid statement environment")
    expected = instructions[pc].scope if pc < len(instructions) else sum(i.kind == "ask" for i in instructions)
    if len(rows) != expected:
        raise ValueError(f"checkpoint expects {expected} answered asks")
    depth = (instructions[pc].witness_scope if pc < len(instructions)
             else sum(i.kind == "await-common" for i in instructions))
    if not isinstance(witnesses, (tuple, list)) or len(witnesses) != depth:
        raise ValueError(f"checkpoint expects {depth} witness bindings")
    if any(value is not None and not _natural(value) for value in witnesses):
        raise ValueError("invalid witness environment")
    if pc == len(instructions):
        return {"op": "done"}
    step = instructions[pc]
    holes = {name for expr in step.operands() for name in expr.params}
    if holes:
        return {"op": "need", "params": sorted(holes)}
    proof_reads = _witness_reads(step)
    if any(witnesses[index] is None for index in proof_reads):
        raise ValueError("instruction requires a current witness")
    values = {}
    for name, expr in step.args.items():
        tape = expr.resolve(witnesses)
        if (step.kind, name) in (("refoliate", "rank"), ("await-common", "transport")):
            # The custodian supplies the event or target case at execution.
            values[name] = tape
        else:
            values[name] = kernel.evaluate(rows, tape)
    turn = {"op": step.kind}
    if proof_reads:
        turn["witness_reads"] = proof_reads
    if step.citations is not None:
        turn["cite"] = step.citations.copy()
    if step.kind == "emit":
        source = [s.source() for s in step.template]
        form = {"version": 1, "program": instantiate(source, values)}
        if step.membrane is not None:
            def evaluate_pin(expr):
                return kernel.evaluate(rows, expr.resolve(witnesses))

            form["membrane"] = [pin.render(evaluate_pin) for pin in step.membrane]
        return {**turn, "form": form}
    turn.update(values)
    if step.quantifier is not None:
        turn["quantifier"] = step.quantifier
        turn["view"] = step.view or "cut"
    return turn
