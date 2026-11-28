"""Canonical keys for what a finite observation can distinguish after any clock word."""
from calculus.notation import nat, sequence
from . import finite_clock_readback, section_join
from .presented_clock import PresentedClock


class ObservationChart:
    """Pay once for the orbit partition of the shared action on ordered pairs."""

    def __init__(self, worker, size, generators):
        self._chart = PresentedClock(size, generators, [])
        tables, relations = [], []
        for g in range(1, self._chart.letters + 1):
            move = self._chart.moves[g]
            tables.append([a * size + b for a in move for b in move])
            relations.extend(([[g], []], [[-g], []]))
        self._pairs = PresentedClock(size * size, tables, relations)
        proof = self._pairs.certificate()
        if worker.exchange(self._pairs.partition_packet(proof)) != [1]:
            raise RuntimeError("CakeML rejected the diagonal clock-orbit certificate")
        self._labels = tuple(proof["classes"])
        self._representatives = frozenset(self._labels)

    @property
    def size(self):
        return self._chart.size

    def partition(self):
        """The verified pair certificate, independent of the reading installed."""
        return self._pairs.certificate()

    def memory(self, readings):
        return ObservationMemory(self, readings)

    def motion(self, worker, word):
        """The checked physical endpoint of this signed word for every starting point."""
        return finite_clock_readback.advance(worker, self._chart, PresentedClock(self.size, [], []),
                                             list(range(self.size)), word, [])


class ObservationMemory:
    """A read vector on one chart and its least future-indistinguishable representatives."""

    def __init__(self, chart, readings):
        self.chart = chart
        size = chart.size
        self.readings = tuple(nat(v) for v in sequence(readings, "observation vector", size))
        labels = chart._labels
        mask = [a == b for a in self.readings for b in self.readings]
        rows = section_join.collect(labels, mask, "all", 0, [])
        selected = {r["representative"] for r in rows if r["selected"]}
        if len(rows) != len(chart._representatives) or {r["representative"] for r in rows} != chart._representatives:
            raise RuntimeError("incomplete merge report for the checked pair partition")
        if any(labels[x * size + x] not in selected for x in range(size)):
            raise RuntimeError("the reading distinguishes an occurrence from itself")
        self.keys = tuple(next(z for z in range(x + 1) if labels[x * size + z] in selected)
                          for x in range(size))

    def advance_key(self, worker, key, word):
        key = self.chart._chart.point(key)
        if self.keys[key] != key:
            raise ValueError("the saved observation key is not canonical")
        return self.keys[finite_clock_readback.follow(worker, self.chart._chart, key, word)]

    def after(self, worker, key, word):
        return self.readings[self.advance_key(worker, key, word)]

    def consistent(self, worker, word, observed):
        """Physical candidates for a supplied reading of exactly this ordered word."""
        observed = nat(observed)
        return [self.readings[z] == observed for z in self.chart.motion(worker, word)]

    def widen(self, key, target, eligible=None):
        """Classify the eligible old fiber by the new reading's canonical keys."""
        if target.chart is not self.chart:
            raise ValueError("widening needs readings on the same checked chart")
        key = self.chart._chart.point(key)
        if eligible is None:
            eligible = [True] * self.chart.size
        if any(type(b) is not bool for b in sequence(eligible, "eligible previous occurrences", self.chart.size)):
            raise ValueError("each occurrence requires a Boolean eligibility flag")
        cases = [x for x, k in enumerate(self.keys) if k == key and eligible[x]]
        if not cases:
            return {"status": "empty"}
        first = cases[0]
        for x in cases[1:]:
            if target.keys[x] != target.keys[first]:
                return {"status": "ask", "positions": [first, x]}
        return {"status": "ready", "key": target.keys[first]}

    def distinguish(self, worker, x, y):
        """Replay an explicit signed word separating two physical occurrences, if any."""
        clock = self.chart._chart
        x, y = clock.point(x), clock.point(y)
        if self.keys[x] == self.keys[y]:
            return None
        pairs = self.chart._pairs
        start = x * clock.size + y
        for end, label in enumerate(self.chart._labels):
            a, b = divmod(end, clock.size)
            if label == self.chart._labels[start] and self.readings[a] != self.readings[b]:
                break
        else:
            raise RuntimeError("separating pair class contained no disagreement")
        route = []
        for cell in pairs.explain(start, end):
            lhs, _ = pairs.relations[cell["relation"]]
            suffix = cell["suffix"]
            route.extend(-g for g in reversed(suffix))
            route.append(lhs[0] if cell["reverse"] else -lhs[0])
            route.extend(suffix)
        moved = self.chart.motion(worker, route)
        if (moved[x], moved[y]) != (a, b):
            raise RuntimeError("the native word replay disagreed with the separating pair")
        return {"word": route, "endpoints": [a, b], "readings": [self.readings[a], self.readings[b]]}
