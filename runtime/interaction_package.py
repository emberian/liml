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
    wires = reader.many(lambda: reader.many(lambda: reader.many(reader.mapping)))
    return entry, resident, wires


def _surface(compiled):
    # The native compiler has checked every row. Project rr_signature from
    # all product controls in one pass, including unreachable private states.
    reader = _Reader(compiled)
    offers = set()
    for label, mode, edges in reader.many(reader.node):
        offers.add((label, int(mode == "event"), len(edges),
                    *(word for tag, arity, _ in edges for word in (tag, arity))))
    reader.finish()
    return tuple(sorted(offers))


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
        fresh = machine.Mounted.install(name, self.options, exchange)
        if _surface(fresh.code) != self.signature:
            raise Refused("resident declaration disagrees with its compiled offers")
        return self._replay(fresh, allowed)
