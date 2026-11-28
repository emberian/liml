"""Read a case's chronological warrant from checked settlement origins.

The caller supplies the actual settled receipt ID and the origins validated at
its cut. A Candle certificate may contract several authorized projections into
one edge. Only the settlement's addressed derivation can supply those hops.
"""
from dataclasses import dataclass

from candle import common
from calculus.notation import nat
from . import scoped_ground_candle as planner, scoped_ground_origins as origins
from .vat import Refused


def receipt_id(record):
    """Identity of the full statement and its proof, stable across custody."""
    return origins._receipt_id(record)


@dataclass(frozen=True)
class TraceStep:
    world: int
    branch: int
    revision: int
    epoch: int
    label: int
    alternative: int


@dataclass(frozen=True)
class WarrantTrace:
    steps: tuple[TraceStep, ...]


@dataclass(frozen=True)
class TraceGap:
    receipt: str
    label: int
    reason: str


def trace_words(trace):
    """Chronological rows of (world, branch, revision, epoch, label, alternative)."""
    return tuple((s.world, s.branch, s.revision, s.epoch, s.label, s.alternative) for s in trace.steps)


def _step(record, label, options, position):
    if nat(position) >= len(options) or options[position] != record["fact"][2]:
        raise Refused("warrant trace selects a different ground witness")
    ticket = record["ticket"]
    return TraceStep(ticket["world"], ticket["branch"], ticket["revision"], ticket["epoch"], label, position)


def trace_case(registry, subject, label):
    """Follow the selected row backwards, then apply its position maps forwards."""
    label = nat(label)
    by_id = {receipt_id(record): record for record in registry}
    pending = []
    seen = set()
    while True:
        record = by_id.get(subject)
        if record is None:
            return TraceGap(subject, label, "missing-origin")
        if subject in seen:
            raise Refused("cyclic warrant origin references")
        seen.add(subject)
        cases = record["claim"]["cases"]
        row = next((i for i, (case, _) in enumerate(cases) if case == label), None)
        if row is None:
            return TraceGap(subject, label, "absent-case")
        options = cases[row][1]
        proof = record["proof"]
        if proof["profile"] == common.PROFILE:
            position = proof["picks"][row]
            break
        derivation = record.get("derivation")
        if derivation is None:
            return TraceGap(subject, label, "missing-derivation")

        keys = derivation["sources"]
        sources = []
        for key in keys:
            if key not in by_id:
                return TraceGap(key, label, "missing-origin")
            sources.append(by_id[key])
        target = dict(record["donor"], caller=record["ticket"]["world"], branch=record["ticket"]["branch"],
                      candidate=record["fact"][2], claim=record["claim"])
        maps = record["rule"].get("row_maps")
        selected, edges = planner.projection_edges(target, sources, maps)
        if selected != sources:
            raise Refused("warrant trace differs from the settled source selection")
        edge = edges[row]
        if edge is None:
            # The delta belongs to this occurrence. Its scoped receipt ID
            # authenticates the particular picks even after graph contraction.
            unpaid = [i for i, route in enumerate(edges) if route is None]
            scope = planner.delta_scope(target, sources, maps, pin_proofs=derivation.get("pin_proofs", False))
            claim = dict(scope=scope, cases=[cases[i] for i in unpaid])
            nodes = origins._residual_graph(claim, target["candidate"], derivation, proof["nodes"])
            leaf = nodes[-1]
            if "picks" not in leaf:
                return TraceGap(derivation["residual"], label, "missing-derivation")
            position = leaf["picks"][unpaid.index(row)]
            break
        prior, source_row, positions = edge
        pending.append((record, label, options, positions))
        subject = keys[prior]
        label = sources[prior]["claim"]["cases"][source_row][0]

    steps = [_step(record, label, options, position)]
    for record, label, options, positions in reversed(pending):
        position = positions[position]
        steps.append(_step(record, label, options, position))
    return WarrantTrace(tuple(steps))
