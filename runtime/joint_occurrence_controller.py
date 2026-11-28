"""Finite public continuations over two pinned physical observation occurrences.

A menu has `start`, a list of `states`, and optional `stops` with old/new pure
Nat OperationProgram bodies. Each state is a list of axis actions. An action
has an `axis`, a `default` successor and a `cases` list of [reply, successor]
overrides. Both sides execute the same public menu. Stop bodies can inspect
control, position, candidate and axis0, axis1, ... at their own occurrence.
"""

from calculus.notation import fields, nat, sequence
from . import json_words, scoped_observation_join
from .capsule_store import digest, packed
from .operation_program import OperationProgram
from .vat import Refused


def _index(n, size, name):
    if nat(n) >= size:
        raise Refused(f"{name} is outside the available range")
    return n


def _states(menu, arity):
    fields(menu, ("start", "states"), ("stops",))
    rows = sequence(menu["states"], "controller states")
    start = _index(menu["start"], len(rows), "initial control")
    states = []
    for row in rows:
        actions = {}
        for edge in sequence(row, "control menu"):
            fields(edge, ("axis", "default", "cases"))
            axis = _index(edge["axis"], arity, "observation axis")
            if axis in actions:
                raise Refused("duplicate axis in a public menu")
            default = _index(edge["default"], len(rows), "default successor")
            cases = {}
            for pair in sequence(edge["cases"], "reply overrides"):
                reply, target = sequence(pair, "reply override", 2)
                if nat(reply) >= 1 << 64 or reply in cases:
                    raise Refused("expected a unique observed word in a reply override")
                cases[reply] = _index(target, len(rows), "reply successor")
            actions[axis] = default, cases
        states.append(actions)
    return start, states


def _stop_programs(menu, arity):
    if "stops" not in menu:
        return None
    bodies = fields(menu["stops"], ("old", "new"))
    inputs = dict.fromkeys(["control", "position", "candidate", *(f"axis{a}" for a in range(arity))], "Nat")
    return tuple(OperationProgram.compile(inputs, {}, "Nat", bodies[side]) for side in ("old", "new"))


def _prefix(parents, state):
    path = []
    while parents[state] is not None:
        state, axis, reply = parents[state]
        path.append([axis, reply])
    return path[::-1]


class JoinedOccurrences:
    """An immutable cut's checked rows, reusable across public controller comparisons."""

    def __init__(self, store, joined):
        joined = json_words.loads(packed(joined))
        fields(joined, ("observation", "seal"))
        event = scoped_observation_join.verify_publication(store, dict(joined, op="verify-scoped-observation-join"))
        item = joined["observation"]
        self._cut = digest([joined["seal"], digest(item), event])
        self._arity = item["arity"]
        self._kernel = store.kernel
        self._rows = tuple(tuple((candidate, tuple(values)) for candidate, values in item[side])
                           for side in ("old_pairs", "new_pairs"))

    def controller(self, menu, old_position, new_position):
        """Pin physical old/new positions and compile a finite public continuation."""
        return OccurrenceController(self, menu, old_position, new_position)


class OccurrenceController:
    def __init__(self, opened, menu, old_position, new_position):
        menu = json_words.loads(packed(menu))
        self._start, self._states = _states(menu, opened._arity)
        self._programs = _stop_programs(menu, opened._arity)
        self._ends = []
        for pos, rows in zip((old_position, new_position), opened._rows):
            _index(pos, len(rows), "occurrence position")
            candidate, readings = rows[pos]
            self._ends.append((pos, candidate, readings))
        self._kernel = opened._kernel
        self._scope = digest([opened._cut, menu, old_position, new_position])

    def _stops(self, state):
        if self._programs is None:
            return 0, 0
        values = []
        for program, (position, candidate, readings) in zip(self._programs, self._ends):
            context = {"control": state, "position": position, "candidate": candidate}
            context.update((f"axis{i}", reply) for i, reply in enumerate(readings))
            values.append(program.run(self._kernel, context).value)
        return values

    def _replies(self, axis):
        return self._ends[0][2][axis], self._ends[1][2][axis]

    def _next(self, state, axis, reply):
        default, cases = self._states[state][axis]
        return cases.get(reply, default)

    def analyze(self):
        """Return a closed set or a separation using the fewest issued axis probes.

        Stopping costs zero probes. A disagreement on the final axis costs one.
        """
        layer = [self._start]
        parents = {self._start: None}
        while layer:
            for state in layer:
                old, new = self._stops(state)
                if old != new:
                    split = {"control": state, "stop": [old, new]}
                    return {"scope": self._scope, "prefix": _prefix(parents, state), "split": split}
            next_layer = []
            for state in layer:
                for axis in self._states[state]:
                    old, new = self._replies(axis)
                    if old != new:
                        split = {"control": state, "axis": axis, "replies": [old, new]}
                        return {"scope": self._scope, "prefix": _prefix(parents, state), "split": split}
                    target = self._next(state, axis, old)
                    if target not in parents:
                        parents[target] = state, axis, old
                        next_layer.append(target)
            layer = next_layer
        return {"scope": self._scope, "closed": sorted(parents)}

    def verify(self, report):
        """Check the supplied closed set or replay the supplied separating path."""
        if not isinstance(report, dict) or report.get("scope") != self._scope:
            raise Refused("controller proof refers to another cut, occurrence pair or menu")
        if "closed" in report:
            fields(report, ("scope", "closed"))
            controls = sequence(report["closed"], "closed controls")
            closed = {_index(q, len(self._states), "certified control") for q in controls}
            if len(closed) != len(controls) or self._start not in closed:
                raise Refused("closed controls must be distinct and include the initial control")
            for q in closed:
                old, new = self._stops(q)
                if old != new:
                    raise Refused("certified control has different stop values")
                for axis in self._states[q]:
                    old, new = self._replies(axis)
                    if old != new or self._next(q, axis, old) not in closed:
                        raise Refused("certified controls fail a permitted public transition")
            return True

        fields(report, ("scope", "prefix", "split"))
        state = self._start
        for pair in sequence(report["prefix"], "public path"):
            axis, reply = sequence(pair, "public action and answer", 2)
            if nat(axis) not in self._states[state] or self._replies(axis) != (nat(reply), reply):
                raise Refused("public path uses an unavailable axis or a nonshared reply")
            state = self._next(state, axis, reply)
        split = report["split"]
        if isinstance(split, dict) and "stop" in split:
            fields(split, ("control", "stop"))
            old, new = self._stops(state)
            expected = {"control": state, "stop": [old, new]}
        else:
            fields(split, ("control", "axis", "replies"))
            axis = nat(split["axis"])
            if axis not in self._states[state]:
                raise Refused("separating axis is unavailable at the reached control")
            old, new = self._replies(axis)
            expected = {"control": state, "axis": axis, "replies": [old, new]}
        if old == new or packed(split) != packed(expected):
            raise Refused("claimed separation differs from the reached observations")
        return True
