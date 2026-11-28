"""Project fixed-witness memberships from eligible scoped ground receipts.

Candle transports membership and conditional acceptance to the new scope.
An authored edge names a source sequent, a case and a value-preserving map
from every old alternative occurrence to a new one. The caller selects
origins by run, custody and provider, and checks authority before deposit.
"""
import re

from candle import common, rowmap, transport
from calculus.notation import fields, nat, sequence
from .capsule_store import packed


def _ground(claim):
    fields(claim, ["scope", "cases"])
    scope, cases = claim["scope"], claim["cases"]
    common.validate_claim(scope, cases)
    if len(scope) != 18 or scope[:2] != [54, 1] or not cases:
        raise ValueError("expected a complete scoped ground claim")
    return scope[7:10]


def validate_maps(row_maps, cases=None):
    """Check declaration syntax. Actual substitution needs the eligible source table."""
    declarations = {}
    allowed = {label for label, _ in cases} if cases is not None else None
    for edge in sequence(row_maps, "ground proof row maps"):
        fields(edge, ["target", "origin", "source", "positions"])
        label = nat(edge["target"])
        nat(edge["source"])
        if label in declarations or (allowed is not None and label not in allowed):
            raise ValueError("duplicate or undeclared row-map target")
        if not isinstance(edge["origin"], str) or not re.fullmatch("[0-9a-f]{64}", edge["origin"]):
            raise ValueError("row map must name an exact source theorem digest")
        for position in sequence(edge["positions"], "ground proof alternative positions"):
            nat(position)
        declarations[label] = edge
    return declarations


def projection_edges(target, sources, row_maps=None):
    """Return selected sources and, for each target row, its edge or an unpaid hole."""
    claim = target["claim"]
    scope = claim["scope"]
    witness = nat(target["candidate"])
    fact = _ground(claim)
    if (witness != fact[2] or [nat(target["world"]), nat(target["root"])] != scope[5:7]
            or [nat(target["caller"]), nat(target["branch"])] != scope[2:4]):
        raise ValueError("ground question disagrees with its bound address or witness")

    declarations = validate_maps(row_maps) if row_maps is not None else {}
    chosen = {}
    selected = []
    for source in sequence(sources, "scoped ground origins"):
        original = source["claim"]
        if _ground(original) != fact or original["scope"][5:7] != scope[5:7]:
            raise ValueError("ground proof origin has a different triple or provider")
        prior = {label: (i, options) for i, (label, options) in enumerate(original["cases"])}
        used = False
        for label, options in claim["cases"]:
            if label in chosen:
                continue
            declaration = declarations.get(label)
            if declaration is None:
                row = prior.get(label)
                if row is None or row[1] != options:
                    continue
                slots = list(range(len(options)))
            else:
                if source["proof"]["event_sha256"] != declaration["origin"]:
                    continue
                row = prior.get(declaration["source"])
                if row is None:
                    continue
                try:
                    slots = rowmap.positions(row[1], options, declaration["positions"])
                except ValueError:
                    # The map may stop type-checking at a later edition. The donor
                    # must supply the complete target row in that circumstance.
                    continue
            chosen[label] = [len(selected), row[0], slots]
            used = True
        if used:
            selected.append(source)
    return selected, [chosen.get(label) for label, _ in claim["cases"]]


def plan(target, sources, row_maps=None):
    """Choose approved projections and list unpaid rows in destination order."""
    selected, edges = projection_edges(target, sources, row_maps)
    cases = target["claim"]["cases"]
    reuse = [label for (label, _), edge in zip(cases, edges) if edge is not None]
    delta = [row for row, edge in zip(cases, edges) if edge is None]
    return selected, reuse, delta


def delta_scope(target, selected, row_maps=None, *, pin_proofs=False):
    """Bind the request to the edition, including selected derivations for an explicit bank."""
    from .scoped_ground import _digest_words

    claim = target["claim"]
    _ground(claim)
    events = [source["proof"]["event_sha256"] for source in selected]
    binding = [claim["cases"], events]
    if row_maps:
        _, edges = projection_edges(target, selected, row_maps)
        binding.extend([row_maps, edges])
    if pin_proofs:
        from .scoped_ground_origins import _receipt_id
        binding.append([_receipt_id(source) for source in selected])
    return [54, 4 if pin_proofs else 2, *claim["scope"][2:], *_digest_words(binding)]


def compose(target, sources, delta_reply=None, row_maps=None, *, pin_proofs=False):
    """Replay the selected Candle graphs and construct the full target proof."""
    selected, edges = projection_edges(target, sources, row_maps)
    claim, witness = target["claim"], target["candidate"]
    delta = [row for row, edge in zip(claim["cases"], edges) if edge is None]
    mapped_labels = {edge["target"] for edge in row_maps or []}
    uses_map = any(edge is not None and label in mapped_labels
                   for (label, _), edge in zip(claim["cases"], edges))
    premises = [dict(claim=s["claim"], proof=s["proof"]) for s in selected]

    if delta:
        from .scoped_ground import direct_certificate

        if delta_reply is None:
            raise ValueError("missing addressed scoped ground residual")
        fields(delta_reply, ["question", "witness", "proof"])
        question = delta_reply["question"]
        fields(question, ["caller", "branch", "slot", "world", "root", "candidate", "claim"])
        slot = nat(question["slot"])
        expected_claim = dict(scope=delta_scope(target, selected, row_maps, pin_proofs=pin_proofs), cases=delta)
        expected = dict(target, slot=target.get("slot", slot), claim=expected_claim)
        if packed(expected) != packed(question) or nat(delta_reply["witness"]) != witness:
            raise ValueError("residual proof has a different scoped question or witness")
        direct_certificate(delta_reply["proof"])
        donor_rows = iter(enumerate(delta))
        for i, edge in enumerate(edges):
            if edge is None:
                index, (_, options) = next(donor_rows)
                edges[i] = [len(premises), index, list(range(len(options)))]
        premises.append(dict(claim=expected_claim, proof=delta_reply["proof"]))
    elif delta_reply is not None:
        raise ValueError("unrequested scoped ground residual")

    if uses_map:
        return transport.compose(claim, witness, premises, row_maps=edges)
    return transport.compose(claim, witness, premises, source_for_case=[edge[0] for edge in edges])
