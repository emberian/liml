"""A portable observation of one-shot ports for a fixed input and display lens."""

from dataclasses import dataclass

from .vat import Refused


def _ordered_names(values):
    if not isinstance(values, (list, tuple)) or any(type(v) is not int or v < 0 for v in values):
        raise Refused("clock view names must be natural numbers")
    names = tuple(values)
    if tuple(sorted(set(names))) != names:
        raise Refused("clock view names must be distinct and ordered")
    return names


@dataclass(frozen=True)
class ClockView:
    steady: tuple
    fibers: tuple

    @classmethod
    def project(cls, chart, armed, *, inputs, visible):
        armed = set(armed)
        if not armed <= chart.grade.keys():
            raise Refused("a projected port must belong to the clock")
        probes, display = {}, {}
        for a in sorted(armed.intersection(inputs)):
            probes.setdefault(chart.grade[a], []).append(a)
        for v in sorted(armed.intersection(visible)):
            display.setdefault(chart.grade[v], []).append(v)
        steady = sorted(v for grade, vs in display.items() if grade not in probes for v in vs)
        fibers = sorted((tuple(vs), tuple(probes[grade])) for grade, vs in display.items() if grade in probes)
        return cls(tuple(steady), tuple(fibers))

    def offer(self):
        return tuple(sorted((*self.steady, *(v for vs, _ in self.fibers for v in vs))))

    def fire(self, a):
        """Update the projected state from one probe, even with its author offline."""
        if type(a) is not int or a < 0:
            raise Refused("a clock probe needs a natural port name")
        return ClockView(self.steady, tuple(row for row in self.fibers if a not in row[1]))

    def capture(self):
        return {"steady": list(self.steady), "fibers": [[list(vs), list(xs)] for vs, xs in self.fibers]}

    @classmethod
    def open(cls, image):
        if not isinstance(image, dict) or set(image) != {"steady", "fibers"} or not isinstance(image["fibers"], list):
            raise Refused("a clock view needs steady names and finite fiber rows")
        steady = _ordered_names(image["steady"])
        rows, displays, probes = [], set(steady), set()
        for row in image["fibers"]:
            if not isinstance(row, list) or len(row) != 2:
                raise Refused("a clock fiber needs its display names and its probe names")
            vs, xs = map(_ordered_names, row)
            if not vs or not xs or displays.intersection(vs) or probes.intersection(xs):
                raise Refused("clock view fibers must be nonempty and disjoint on each side")
            rows.append((vs, xs))
            displays.update(vs)
            probes.update(xs)
        if probes.intersection(steady) or any((set(vs) & probes) - set(xs) for vs, xs in rows):
            raise Refused("a visible probe must close its own fiber")
        if sorted(rows) != rows:
            raise Refused("clock view fibers must have canonical display order")
        return cls(steady, tuple(rows))
