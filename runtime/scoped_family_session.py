"""Judge a dependent handler return at its saved invocation and the receiving cut."""

from dataclasses import dataclass, replace

from . import scoped_family
from .operation_program import encode_value
from .vat import Refused


@dataclass(frozen=True)
class FamilyWait:
    invocation: object
    row: tuple
    family: tuple
    journal: tuple
    claims: tuple
    missing: tuple


@dataclass(frozen=True)
class FamilyProof:
    original: tuple
    family: tuple
    argument_type: object
    alias: str
    row: tuple
    journal: tuple
    enclosed: tuple
    claims: tuple
    archive: tuple


def edition_binding(bound, family):
    return replace(bound, operation=replace(bound.operation, result=family))


def judge(fabric, via, parked, edition, row, journal):
    original = via.binding.operation
    current = parked.family if parked is not None else original.result
    if parked is not None and (parked.invocation != via or parked.row != row or parked.journal != journal):
        raise Refused("parked return changed its invoked occurrence, result or reached journal")
    if edition is not None:
        target = scoped_family.family_type(edition)
        if parked is None or not scoped_family.extends(current, target):
            raise Refused("a parked family requires a later edition preserving every earlier case")
        current = target
    if current != original.result:
        binding = edition_binding(via.binding, current)
        operation = binding.operation
        caller, provider = via.outward.sender, binding.provider
        fabric._grant("strengthen", original.issuer, provider, operation, binding)
        fabric._grant("call", caller, provider, operation, binding)
        fabric._grant("return", provider, caller, operation, binding)
    checked = scoped_family.assess(fabric.kernel, current, row, journal, fabric.family_facts(via))
    required = tuple(dict.fromkeys(slot[1:] for slot in checked.slots))
    missing = set(checked.missing)
    fabric.family_checked(required, tuple(fact for fact in required if fact not in missing))
    if checked.proof is None:
        return FamilyWait(via, row, current, journal, checked.slots, checked.missing)
    return current, checked


def receive(fabric, via, alias, current, row, journal, nested, checked, words):
    if tuple(words) != (len(checked.proof), *checked.proof):
        raise Refused("the returned proof differs from the checked family archive")
    original = via.binding.operation
    proof = FamilyProof(original.result, current, original.argument, alias, row, journal, nested,
                        checked.slots, checked.proof)
    # This host-only reference never enters the portable archive. Replaying
    # the image at another vat issues a new local receipt for that run.
    object.__setattr__(proof, "_history", fabric._history)
    return proof


def itinerary(proof, case_id):
    """Read an issued path. A raw Ground or a gap has no complete path."""
    issued = getattr(proof, "_history", {}).get(proof.row)
    if getattr(issued, "proof", None) is not proof:
        raise Refused("itinerary requires an issued scoped family reply")
    return getattr(proof, "_itineraries", {}).get(case_id, ())


def check_answer(kernel, required, argument, answer, prefix, alias):
    proof = answer.proof
    if not isinstance(proof, FamilyProof):
        raise Refused("dependent answer requires an admitted family proof")
    issued = getattr(proof, "_history", {}).get(proof.row)
    if (getattr(issued, "proof", None) is not proof
            or proof.alias != alias or proof.original != required
            or proof.journal != (*prefix, *proof.enclosed) or answer.rows != (*proof.enclosed, proof.row)
            or proof.row[6] != encode_value(proof.argument_type, argument)
            or proof.row[7] != encode_value(required, answer.value)):
        raise Refused("the dependent answer lacks this admitted argument, result or evidence")
