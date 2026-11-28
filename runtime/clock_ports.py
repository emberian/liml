"""Compile a finite family of one-shot clock fibers to a mounted resident table."""

from .interaction_machine import Mounted
from .vat import Refused


class ClockPorts:
    """Each external name is a zero-field event. Firing it settles its armed fiber."""

    def __init__(self, fibers):
        self.grade = {}
        for index, fiber in enumerate(fibers):
            for name in fiber:
                if type(name) is not int or name < 0 or name in self.grade:
                    raise Refused("clock ports need distinct natural names")
                self.grade[name] = index
        self.names = tuple(sorted(self.grade))

    def after(self, live, name):
        """An unavailable input is refused by the resident and leaves its cut unchanged."""
        if name not in live:
            return live
        return tuple(v for v in live if self.grade[v] != self.grade[name])

    def separating_probe(self, live, other, current, *, inputs, visible):
        """The shortest allowed probe history and a visible port that distinguishes it."""
        visible = tuple(visible)
        for v in visible:
            if (v in live) != (v in current):
                return (), v
        for a in inputs:
            left = self.after(live, a)
            right = other.after(current, a)
            for v in visible:
                if (v in left) != (v in right):
                    return (a,), v
        return None

    def resident(self, label=0):
        """Enumerate reachable rows in canonical external port order."""
        states = [self.names]
        index = {self.names: 0}
        rows = []
        for live in states:
            edges = []
            for name in live:
                later = self.after(live, name)
                if later not in index:
                    index[later] = len(states)
                    states.append(later)
                edges.append([name, 0, index[later]])
            rows.append([label, "event", edges])
        return rows

    def mount(self, exchange, *, name="clock", label=0):
        return Mounted.install(name, {"entry": 0, "resident": self.resident(label), "wires": []}, exchange)
