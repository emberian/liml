"""Attach a historically checked itinerary to one admitted dependent reply."""
from dataclasses import asdict

from . import scoped_warrant_trace
from .capsule_store import packed
from .scoped_operations import FamilyCallReceipt
from .vat import Refused


def attach(event, references, records, parked, revision):
    if not isinstance(event, FamilyCallReceipt) or not parked or parked.get("status") != "family-wait":
        raise Refused("warrant itinerary requires its parked family return")
    proof = event.proof
    wait = parked["event"]
    issued = asdict(proof)
    if (packed(wait["invocation"]) != packed(asdict(event.invocation))
            or packed(wait["row"]) != packed(issued["row"]) or packed(wait["journal"]) != packed(issued["journal"])
            or packed(wait["claims"]) != packed(issued["claims"]) or packed(wait["family"]) != packed(issued["family"])):
        raise Refused("warrant itinerary refers to a different reached return")
    if not isinstance(references, list) or not references or any(not isinstance(k, str) for k in references):
        raise Refused("expected settled receipt references for the reached family")
    registry = {scoped_warrant_trace.receipt_id(r): r for r in records}
    facts = set()
    paths = {}
    for key in references:
        record = registry.get(key)
        if record is None or record["ticket"]["revision"] != revision:
            raise Refused("warrant itinerary lacks a receipt at this cut")
        ground = tuple(record["fact"])
        labels = [label for label, *tail in proof.claims if tuple(tail) == ground]
        if (not labels or ground in facts
                or [label for label, _ in record["claim"]["cases"]] != labels):
            raise Refused("warrant itinerary differs from the paid cases")
        facts.add(ground)
        for label in labels:
            trace = scoped_warrant_trace.trace_case(records, key, label)
            if isinstance(trace, scoped_warrant_trace.WarrantTrace):
                paths[label] = tuple((s.label, s.alternative, s.world, s.branch, s.epoch)
                                     for s in trace.steps)
    object.__setattr__(proof, "_itineraries", paths)
