"""Join two finite clock observations and request the still-undetermined reactions."""

from dataclasses import dataclass

from .clock_ports import ClockPorts
from .clock_view import ClockView
from .vat import Refused


@dataclass(frozen=True)
class ScopedView:
    inputs: frozenset
    visible: frozenset
    view: ClockView

    @classmethod
    def open(cls, image, *, inputs, visible):
        domains = tuple(tuple(names) for names in (inputs, visible))
        if any(type(n) is not int or n < 0 for names in domains for n in names):
            raise Refused("a clock scope needs natural port names")
        inputs, visible = map(frozenset, domains)
        view = ClockView.open(image)
        if not visible.issuperset(view.offer()) or any(not inputs.issuperset(xs) for _, xs in view.fibers):
            raise Refused("clock view names fall outside its scope")
        return cls(inputs, visible, view)


@dataclass(frozen=True)
class ProbeDebt:
    probe: int
    visible: int


class _FiberConstraints:
    """Equalities from closing probes and disequalities from surviving displays."""

    def __init__(self, eligible):
        self.parent = {a: a for a in eligible}
        self.apart = set()

    def root(self, a):
        while self.parent[a] != a:
            self.parent[a] = self.parent[self.parent[a]]
            a = self.parent[a]
        return a

    def record(self, a, v, closes):
        if closes:
            self.parent[self.root(a)] = self.root(v)
        else:
            self.apart.add((a, v))

    def exclusions(self):
        forbidden = set()
        for a, v in self.apart:
            x, y = self.root(a), self.root(v)
            if x == y:
                raise Refused("the clock views both identify and separate the same fibers")
            forbidden.update(((x, y), (y, x)))
        return forbidden


def join_views(left, right, answers=()):
    """Replay tagged answers at this cut until the joint view or the next debt is known.

    A reply (a, v, b) says whether firing a at the original cut closes lit
    display v. The two projected views and their scopes are needed on replay.
    """
    inputs, visible = left.inputs | right.inputs, left.visible | right.visible
    sides = ((left, set(left.view.offer())), (right, set(right.view.offer())))
    lit = sides[0][1] | sides[1][1]
    if any(lit.intersection(side.visible) != offered for side, offered in sides):
        raise Refused("clock views disagree about an initially visible port")
    # A hidden input with no effects on either display is observationally
    # equivalent to an active singleton until more evidence connects it.
    eligible = inputs.union(lit).difference(visible - lit)
    constraints = _FiberConstraints(eligible)
    for side, offered in sides:
        for a in side.inputs:
            later = set(side.view.fire(a).offer())
            for v in offered:
                closes = v not in later
                if a in eligible:
                    constraints.record(a, v, closes)
                elif closes:
                    raise Refused("a visibly unavailable input closes a port")

    replies, missing = iter(answers), object()
    # Equality classes can only coalesce, and distinctness is permanent.
    # A decided pair stays decided throughout this single pass.
    forbidden = constraints.exclusions()
    for a in sorted(inputs & eligible):
        for v in sorted(lit):
            x, y = constraints.root(a), constraints.root(v)
            if x == y or (x, y) in forbidden:
                continue
            reply = next(replies, missing)
            if reply is missing:
                return ProbeDebt(a, v)
            if (not isinstance(reply, (list, tuple)) or len(reply) != 3
                    or any(type(n) is not int for n in reply[:2])
                    or tuple(reply[:2]) != (a, v) or type(reply[2]) is not bool):
                raise Refused("the clock answer does not match the outstanding probe")
            constraints.record(a, v, reply[2])
            forbidden = constraints.exclusions()
    if next(replies, missing) is not missing:
        raise Refused("unexpected answer after the clock join was complete")
    chart = ClockPorts({a: constraints.root(a) for a in eligible})
    return ClockView.project(chart, eligible, inputs=inputs, visible=visible)
