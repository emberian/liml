"""Compile a finite family of one-shot clock fibers to a mounted resident table."""

from .interaction_machine import Mounted
from .vat import Refused


class ClockPorts:
    """Each external name is a zero-field event. Firing it settles its armed fiber."""

    def __init__(self, fibers):
        self.grade = {}
        entries = (fibers.items() if isinstance(fibers, dict) else
                   ((name, index) for index, fiber in enumerate(fibers) for name in fiber))
        for name, grade in entries:
            if type(name) is not int or name < 0 or name in self.grade:
                raise Refused("clock ports need distinct natural names")
            if type(grade) is not int or grade < 0:
                raise Refused("clock fiber labels must be naturals")
            self.grade[name] = grade
        self.names = tuple(sorted(self.grade))

    def after(self, live, name):
        """An unavailable input is refused by the resident and leaves its cut unchanged."""
        if name not in live:
            return live
        return tuple(v for v in live if self.grade[v] != self.grade[name])

    def separating_probe(self, live, other, current, *, inputs, visible):
        """The shortest allowed probe history and a visible port that distinguishes it."""
        visible = tuple(visible)
        live, current = set(live), set(current)
        if not live <= self.grade.keys() or not current <= other.grade.keys():
            raise Refused("an armed port must have a clock fiber")
        for v in visible:
            if (v in live) != (v in current):
                return (), v
        armed_visible = [v for v in visible if v in live]
        for a in inputs:
            for v in armed_visible:
                left_closes = a in live and self.grade[a] == self.grade[v]
                right_closes = a in current and other.grade[a] == other.grade[v]
                if left_closes != right_closes:
                    return (a,), v
        return None

    def resident(self, label=0, *, armed=None):
        """Enumerate reachable rows from a chosen cut in canonical port order."""
        start = self.names if armed is None else tuple(sorted(set(armed)))
        if not all(v in self.grade for v in start):
            raise Refused("an armed port must have a clock fiber")
        states = [start]
        index = {start: 0}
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

    def mount(self, exchange, *, name="clock", label=0, armed=None):
        return Mounted.install(name, {"entry": 0, "resident": self.resident(label, armed=armed),
                                      "wires": []}, exchange)
