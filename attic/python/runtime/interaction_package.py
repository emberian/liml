"""A replayable resident implementation, independent of its issuing graph.

Version 1 words are version, source entry, source table, wire stack, signature,
message tape, reached joint PC and final offer. Lists use a natural count.
Tables, messages and offers use the native resident worker's field order.
Receiver grants and graph tickets are supplied at the destination.
"""
from dataclasses import dataclass

from . import interaction_machine as machine
from .vat import Refused


class _Reader:
    def __init__(self, words):
        self.words = tuple(map(machine._nat, machine._sequence(words)))
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        if end > len(self.words):
            raise Refused("truncated resident package")
        block = self.words[self.pos:end]
        self.pos = end
        return block

    def word(self):
        return self.take(1)[0]

    def many(self, read):
        count = self.word()
        if count > len(self.words) - self.pos:
            raise Refused("truncated resident package list")
        return tuple(read() for _ in range(count))

    def finish(self):
        if self.pos != len(self.words):
            raise Refused("trailing resident package words")

    def node(self):
        label, mode = self.take(2)
        if mode > 1:
            raise Refused("unknown resident delivery mode")
        return label, ("signal", "event")[mode], self.many(lambda: self.take(3))

    def mapping(self):
        inner, outer = self.take(2)
        return inner, outer, self.many(lambda: self.take(3))

    def offer(self):
        start = self.pos
        _, _, arms = self.take(3)
        self.take(2 * arms)
        return machine._offer(self.words[start:self.pos])

    def message(self):
        start = self.pos
        self.offer()
        _, fields = self.take(2)
        self.take(fields)
        return self.words[start:self.pos]


def _recipe(options):
    if not isinstance(options, dict) or options.keys() != {"entry", "resident", "wires"}:
        raise Refused("resident package requires entry, resident and wires")
    return (machine._nat(options["entry"]), *machine._list(options["resident"], machine._node),
            *machine.wire_words(options["wires"]))


def _read_recipe(reader):
    entry = reader.word()
    resident = reader.many(reader.node)
    return entry, resident, _read_stack(reader)


def _read_stack(reader):
    return reader.many(lambda: reader.many(lambda: reader.many(reader.mapping)))


def _read_table(code):
    reader = _Reader(code)
    rows = reader.many(reader.node)
    reader.finish()
    return rows


def _surface(compiled):
    # The native compiler has checked every row. Project rr_signature from
    # all product controls in one pass, including unreachable private states.
    offers = set()
    for label, mode, edges in _read_table(compiled):
        offers.add((label, int(mode == "event"), len(edges),
                    *(word for tag, arity, _ in edges for word in (tag, arity))))
    return tuple(sorted(offers))


def replay_rows(rows):
    """Freeze the receiver's (issuing control, complete message) approval rows."""
    try:
        iterator = iter(rows)
    except TypeError as error:
        raise Refused("expected replay approval rows") from error
    frozen = []
    for row in iterator:
        if len(machine._sequence(row)) != 2:
            raise Refused("a replay approval needs an issuing control and a complete message")
        pc, message = row
        reader = _Reader(message)
        frozen.append((machine._nat(pc), reader.message()))
        reader.finish()
    return tuple(frozen)


@dataclass(frozen=True)
class ReplayStages:
    """Receiver-owned approvals in the two distinct compiled address spaces."""
    inner: tuple
    outer: tuple

    def __post_init__(self):
        object.__setattr__(self, "inner", replay_rows(self.inner))
        object.__setattr__(self, "outer", replay_rows(self.outer))

    @classmethod
    def pair(cls, inner, outer):
        return cls(inner, outer)


_ABSENT = object()


@dataclass(frozen=True)
class ResidentPackage:
    entry: int
    resident: tuple
    wires: tuple
    signature: tuple
    history: tuple
    pc: int
    offer: tuple

    @property
    def options(self):
        return {"entry": self.entry, "resident": self.resident, "wires": self.wires}

    @property
    def offers(self):
        """Every issuing offer in order, including repetitions, then the open offer."""
        return tuple(msg[:3 + 2 * msg[2]] for msg in self.history) + (self.offer,)

    def coordinates(self, pc):
        """Unpack a joint control into the source PC and inside-first private PCs."""
        source = machine._nat(pc)
        outer_first = []
        for wire in reversed(self.wires):
            if not wire:
                raise Refused("empty private wire")
            source, private = divmod(source, len(wire))
            outer_first.append(private)
        if source >= len(self.resident):
            raise Refused("control outside resident package")
        return source, tuple(reversed(outer_first))

    def words(self):
        return (1, *_recipe(self.options), *machine._list(self.signature, tuple),
                *machine._list(self.history, tuple), self.pc, *self.offer)

    @classmethod
    def from_words(cls, words):
        """Decode a complete canonical packet. Native admission happens at restore."""
        reader = _Reader(words)
        if reader.word() != 1:
            raise Refused("unsupported resident package version")
        recipe = _read_recipe(reader)
        signature = reader.many(reader.offer)
        if signature != tuple(sorted(set(signature))):
            raise Refused("noncanonical resident package signature")
        result = cls(*recipe, signature, reader.many(reader.message), reader.word(), reader.offer())
        reader.finish()
        return result

    @classmethod
    def capture(cls, mounted, options):
        """Bind the observed machine and complete tape to the original implementation."""
        reader = _Reader(_recipe(options))
        entry, resident, wires = _read_recipe(reader)
        reader.finish()
        history = tuple(tuple(msg) for msg in mounted.history)
        package = cls(entry, resident, wires, _surface(mounted.code), history, mounted.pc, mounted.offer)
        fresh = machine.Mounted.install(mounted.name, package.options, mounted.exchange)
        if (fresh.entry, fresh.code) != (mounted.entry, mounted.code):
            raise Refused("capture recipe compiled to a different resident")
        package._replay(fresh, None)
        return package

    def _replay(self, fresh, allowed):
        fresh.replay(self.history, allowed)
        if (fresh.pc, fresh.offer) != (self.pc, self.offer):
            raise Refused("archived resident cut disagrees with its replay")
        return fresh

    def restore(self, name, exchange, *, allowed):
        """Recompile and readmit at this receiver's (joint PC, full message) cut."""
        if allowed is None:
            raise Refused("restoring a resident package requires a receiving cut")
        if isinstance(allowed, ReplayStages):
            raise Refused("a single resident stage requires a flat receiving cut")
        fresh = machine.Mounted.install(name, self.options, exchange)
        if _surface(fresh.code) != self.signature:
            raise Refused("resident declaration disagrees with its compiled offers")
        return self._replay(fresh, allowed)

    def envelop(self, name, exchange, wires, *, allowed):
        """Open new outside wires at zero after readmitting the inner history."""
        inside = self.restore(name, exchange, allowed=allowed)
        reader = _Reader(machine.wire_words(wires))
        stack = _read_stack(reader)
        reader.finish()
        source = _read_table(inside.code)
        options = {"entry": inside.pc, "resident": source, "wires": stack}
        live = machine.Mounted.install(name, options, exchange)
        outer = ResidentPackage(inside.pc, source, stack, _surface(live.code), (), live.pc, live.offer)
        return EnvelopedPackage(self, outer), live


@dataclass(frozen=True)
class EnvelopedPackage:
    """Two native stages with a change of public offer language between them.

    Each stage can be decoded on its own. The outer source table duplicates
    the compiled inner implementation so its entry and code can be checked
    against the actual audited boundary before the new journal is admitted.
    """
    inner: ResidentPackage
    outer: ResidentPackage

    @property
    def options(self):
        return self.outer.options

    @property
    def history(self):
        return self.outer.history

    @property
    def pc(self):
        return self.outer.pc

    @property
    def signature(self):
        return self.outer.signature

    @property
    def offer(self):
        return self.outer.offer

    def words(self):
        before, after = self.inner.words(), self.outer.words()
        return (2, len(before), *before, len(after), *after)

    @classmethod
    def from_words(cls, words):
        reader = _Reader(words)
        if reader.word() != 2:
            raise Refused("unsupported envelopment version")
        before = ResidentPackage.from_words(reader.take(reader.word()))
        after = ResidentPackage.from_words(reader.take(reader.word()))
        reader.finish()
        return cls(before, after)

    def capture(self, live):
        """Extend only the post-envelopment tape from this installation."""
        after = ResidentPackage.capture(live, self.outer.options)
        if after.history[:len(self.outer.history)] != self.outer.history:
            raise Refused("capture changed a previously admitted outer reply")
        return EnvelopedPackage(self.inner, after)

    def coordinates(self, pc):
        inner_pc, outside = self.outer.coordinates(pc)
        source_pc, inside = self.inner.coordinates(inner_pc)
        return source_pc, inside + outside

    def restore(self, name, exchange, *, allowed=_ABSENT, inner_allowed=_ABSENT, outer_allowed=_ABSENT):
        """Audit the two journals in their own control spaces across this cut."""
        if allowed is _ABSENT:
            allowed = ReplayStages.pair(inner_allowed, outer_allowed)
        elif not isinstance(allowed, ReplayStages) or inner_allowed is not _ABSENT or outer_allowed is not _ABSENT:
            raise Refused("an enveloped resident requires one independently supplied pair of replay cuts")
        before = self.inner.restore(name, exchange, allowed=allowed.inner)
        if self.outer.entry != before.pc or self.outer.resident != _read_table(before.code):
            raise Refused("outer resident does not continue from the audited inner implementation and PC")
        return self.outer.restore(name, exchange, allowed=allowed.outer)


def decode_package(words):
    """Decode an ordinary or enveloped implementation from its version word."""
    if machine._sequence(words):
        version = machine._nat(words[0])
        if version == 1:
            return ResidentPackage.from_words(words)
        if version == 2:
            return EnvelopedPackage.from_words(words)
    raise Refused("unknown implementation package version")
