"""Finite public worlds for a native resident's reply-dependent offers.

At a world the implementation may publish any one of its declared offers.
It then owes the successor for *each* constructor of the offer it published.
Resident branch destinations depend on the tag. All payloads of the required
width take that same transition. A contract describes future public behavior
at the installation cut, independently of admission of its archived history.
"""
from collections import deque
from dataclasses import dataclass, field
from types import MappingProxyType

from . import interaction_machine as machine
from .interaction_package import _Reader, _read_table
from .vat import Refused


@dataclass(frozen=True)
class ContractFailure:
    pc: int
    world: int
    offer: tuple
    trace: tuple


def _descriptor(words):
    reader = _Reader(words)
    offer = reader.offer()
    reader.finish()
    if len(set(offer[3::2])) != offer[2]:
        raise Refused("duplicate constructor tag in contract offer")
    return offer


def _world(index, count):
    if machine._nat(index) >= count:
        raise Refused("world outside interaction contract")
    return index


def _opening(mounted):
    pc, code, offered = machine._nat(mounted.pc), mounted.code, mounted.offer
    start = machine._ask(mounted.exchange, [2, pc, *code])
    if machine._offer(machine._success(start, 1)) != offered:
        raise Refused("mounted opening offer disagrees with its compiled control")
    return pc, code


def _compiled_offers(code):
    table = []
    for label, mode, edges in _read_table(code):
        offer = (label, int(mode == "event"), len(edges),
                 *(word for tag, width, _ in edges for word in (tag, width)))
        table.append((offer, edges))
    return table


@dataclass(frozen=True)
class ContractWitness:
    """A finite relation reusable at any actual control and public world it covers."""
    contract: "InteractionContract"
    root: tuple
    relation: tuple

    def __post_init__(self):
        def pair(row):
            if len(machine._sequence(row)) != 2:
                raise Refused("contract witness needs a control and a public world for each pair")
            return tuple(map(machine._nat, row))

        object.__setattr__(self, "root", pair(self.root))
        object.__setattr__(self, "relation", tuple(pair(p) for p in self.relation))

    def _decision(self, exchange, code, root):
        request = [7, *root, *code, *self.contract.words(), len(self.relation),
                   *(word for pair in self.relation for word in pair)]
        answer = exchange(request)
        if (not isinstance(answer, (tuple, list)) or len(answer) != 1
                or type(answer[0]) is not int or answer[0] not in (0, 1)):
            raise RuntimeError("resident worker did not return an opcode 7 certificate decision")
        return bool(answer[0])

    def check(self, mounted, world):
        """Recheck the relation on this implementation, rooted at its current control."""
        world = _world(world, len(self.contract.worlds))
        pc, code = _opening(mounted)
        return self._decision(mounted.exchange, code, (pc, world))

    def gaps(self, mounted, world):
        """Diagnose one layer of missing successor evidence and incompatible pairs.

        Includes the current root when absent. Examines every supplied pair,
        including pairs independently chosen by a donor. Uses no worker calls.
        """
        at = (machine._nat(mounted.pc), machine._nat(world))
        table = _compiled_offers(mounted.code)
        supplied = set(self.relation)
        missing = {at} - supplied
        conflicts = set()
        for pair in supplied:
            targets = self.contract._successors(table, pair)
            if targets is None:
                conflicts.add(pair)
            else:
                missing.update(target for _, target in targets if target not in supplied)
        return tuple(sorted(missing)), tuple(sorted(conflicts))


@dataclass(frozen=True)
class InteractionContract:
    """Each row is a set of (complete offer, successor worlds in arm order)."""
    worlds: tuple
    _choices: tuple = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        rows = machine._sequence(self.worlds)
        if not rows:
            raise Refused("an interaction contract requires at least one world")
        worlds = []
        for row in rows:
            choices = {}
            for choice in machine._sequence(row):
                if len(machine._sequence(choice)) != 2:
                    raise Refused("contract choice requires an offer and its successor worlds")
                offer = _descriptor(choice[0])
                targets = tuple(_world(w, len(rows)) for w in machine._sequence(choice[1]))
                if len(targets) != offer[2] or offer in choices:
                    raise Refused("each offered constructor requires one unambiguous successor")
                choices[offer] = targets
            worlds.append(tuple(sorted(choices.items())))
        object.__setattr__(self, "worlds", tuple(worlds))
        object.__setattr__(self, "_choices", tuple(MappingProxyType(dict(row)) for row in worlds))

    @classmethod
    def uniform(cls, menu):
        choices = []
        for words in machine._sequence(menu):
            offer = _descriptor(words)
            choices.append((offer, (0,) * offer[2]))
        return cls((choices,))

    def words(self):
        """Version, world count, then counted alternatives of offer followed by targets."""
        def choice_words(choice):
            offer, targets = choice
            return (*offer, *targets)

        return (1, *machine._list(self.worlds, lambda choices: machine._list(choices, choice_words)))

    @classmethod
    def from_words(cls, words):
        reader = _Reader(words)
        if reader.word() != 1:
            raise Refused("unsupported interaction contract version")

        def choice():
            offer = reader.offer()
            return offer, reader.take(offer[2])

        rows = reader.many(lambda: reader.many(choice))
        reader.finish()
        contract = cls(rows)
        if contract.worlds != rows:
            raise Refused("noncanonical order of contract alternatives")
        return contract

    def advance(self, world, full_message):
        choices = self._choices[_world(world, len(self.worlds))]
        reader = _Reader(full_message)
        offer = reader.offer()
        tag, width = reader.take(2)
        reader.take(width)
        reader.finish()
        if offer in choices:
            for i, (key, arity) in enumerate(zip(offer[3::2], offer[4::2])):
                if (key, arity) == (tag, width):
                    return choices[offer][i]
        raise Refused("message does not inhabit an offered constructor at this contract world")

    def _successors(self, table, pair):
        pc, world = pair
        if pc >= len(table) or world >= len(self.worlds):
            return None
        offer, edges = table[pc]
        next_worlds = self._choices[world].get(offer)
        if next_worlds is None:
            return None
        return ((tag, (dest, target)) for (tag, _, dest), target in zip(edges, next_worlds))

    def refinement(self, mounted, world):
        """Return a shortest bad path or a checked witness for the reachable pairs.

        Native opcode 2 validates the full compiled code and the opening offer.
        Following its checked branch destinations represents every payload of the
        chosen arity without constructing even one dummy payload.
        Each pair of joint control and public world enters the queue at most once.
        Positive results require opcode 7 to certify the root and closure of
        this relation under every offered constructor at every included pair.
        """
        world = _world(world, len(self.worlds))
        pc, code = _opening(mounted)
        table = _compiled_offers(code)
        root = (pc, world)
        pending = deque([root])
        parents = {root: None}
        while pending:
            at = pending.popleft()
            pc, world = at
            successors = self._successors(table, at)
            if successors is None:
                trace = []
                while parents[at] is not None:
                    at, tag = parents[at]
                    trace.append((table[at[0]][0], tag))
                return ContractFailure(pc, world, table[pc][0], tuple(reversed(trace)))
            for tag, target in successors:
                if target not in parents:
                    parents[target] = (at, tag)
                    pending.append(target)

        witness = ContractWitness(self, root, parents)
        if not witness._decision(mounted.exchange, code, root):
            raise Refused("resident worker rejected the generated public contract certificate")
        return witness

    def counterexample(self, mounted, world):
        """Find a shortest bad path of (issuing offer, tag), or None on refinement."""
        result = self.refinement(mounted, world)
        return result if isinstance(result, ContractFailure) else None

    def accepts(self, mounted, world):
        return self.counterexample(mounted, world) is None
