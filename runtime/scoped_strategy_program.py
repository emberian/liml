"""A typed resident selects support for the common witness at a scoped return.

Each archive, followed by each available fresh case, supplies one lexical
environment. Its program can ask about that option, bind the answer, and run
another request that depends on it. The source expression VM evaluates the
arguments, tests and final (enabled, priority) pair. Restoring a suspension
reconstructs those continuations from the program, current menu and journal.
The owner supplies the menu from scoped_supports.describe and its current ticket.
"""
from dataclasses import dataclass

from calculus.notation import fields, nat, sequence
from .capsule_store import packed
from .operation_program import OperationCursor, OperationProgram
from .vat import Refused


INPUTS = dict.fromkeys(
    ("ordinal", "label", "coverage_count", "case_count", "issuer_world", "issuer_branch",
     "issuer_epoch", "issuer_revision", "owner_world", "owner_branch", "owner_epoch",
     "provider_world", "provider_root", "root", "question", "witness"), "Nat")
INPUTS["fresh"] = "Bool"

OPTIONAL_NAT = ("Pair", "Bool", "Nat")
OPERATIONS = {
    "covers": ("Nat", "Bool"),
    "caseAt": ("Nat", OPTIONAL_NAT),
    "alternative": (("Pair", "Nat", "Nat"), OPTIONAL_NAT),
    "proofWord": ("Nat", OPTIONAL_NAT),
    "originWord": ("Nat", OPTIONAL_NAT),
}


def _reads_external(node):
    if isinstance(node, dict):
        return (bool(node.keys() & {"field", "evidence", "receipt", "warrant", "itinerary"})
                or any(map(_reads_external, node.values())))
    return isinstance(node, (list, tuple)) and any(map(_reads_external, node))


def validate(source):
    """Type-check the authored source against the fields and requests this menu exports."""
    fields(source, ["order", "program"])
    if source["order"] not in ("ascending", "descending"):
        raise Refused("support strategy order must be ascending or descending")
    program = OperationProgram.from_source(source["program"])
    if (any(INPUTS.get(k) != t for k, t in program.input_types.items())
            or any(OPERATIONS.get(k) != t for k, t in program.operation_types.items())
            or program.result_type != OPTIONAL_NAT):
        raise Refused("support strategy has an incompatible input, operation or result type")
    if _reads_external(source["program"]["body"]):
        raise Refused("a support strategy must read the menu through its inputs and operations")
    return program


@dataclass(frozen=True)
class _Option:
    origin: str | None
    event: str | None
    ticket: dict
    labels: tuple

    def reply(self, query, argument, alternatives):
        if query == "covers":
            return argument in self.labels
        if query == "caseAt":
            return [True, self.labels[argument]] if argument < len(self.labels) else [False, 0]
        if query == "alternative":
            label, index = argument
            row = alternatives[label] if label in self.labels else ()
            return [True, row[index]] if index < len(row) else [False, 0]
        # SHA-256, indexed in four 64-bit words from the most significant end.
        identifier = {"proofWord": self.event, "originWord": self.origin}[query]
        if identifier is None or argument >= 4:
            return [False, 0]
        return [True, int(identifier[16 * argument:16 * (argument + 1)], 16)]


def _options(menu):
    for offer in menu["offers"]:
        yield _Option(offer["id"], offer["event"], offer["ticket"], tuple(offer["labels"]))
    for row in menu["cases"]:
        if row["can_request"]:
            yield _Option(None, None, menu["ticket"], (row["label"],))


def _bank(order, grades, labels):
    # A stable sort retains registry order for ties. An accepted archive may
    # cover several later cases so the prospective donor pays only the residue.
    archives = [(priority, opt) for priority, opt in grades if opt.origin is not None]
    archives.sort(key=lambda pair: pair[0], reverse=order == "descending")
    covered, origins = set(), []
    for _, opt in archives:
        if any(label not in covered for label in opt.labels):
            covered.update(opt.labels)
            origins.append(opt.origin)
    fresh = [opt.labels[0] for _, opt in grades if opt.origin is None and opt.labels[0] not in covered]
    covered.update(fresh)
    return {"origins": origins, "fresh": fresh}, [label for label in labels if label not in covered]


def _election(kernel, source, menu):
    """Yield each evaluated request and resume its native continuation on a menu answer."""
    program = validate(source)
    scope = menu["claim"]["scope"]
    alternatives = dict(menu["claim"]["cases"])
    context = dict(case_count=len(alternatives), owner_world=scope[2], owner_branch=scope[3],
                   owner_epoch=scope[4], provider_world=scope[5], provider_root=scope[6],
                   root=scope[7], question=scope[8], witness=scope[9])
    grades = []
    for ordinal, opt in enumerate(_options(menu)):
        issuer = opt.ticket
        values = dict(context, ordinal=ordinal, fresh=opt.origin is None, label=opt.labels[0],
                      coverage_count=len(opt.labels), issuer_world=issuer["world"], issuer_branch=issuer["branch"],
                      issuer_epoch=issuer["epoch"], issuer_revision=issuer["revision"])
        cursor = program.cursor(kernel, {name: values[name] for name in program.input_types})
        while isinstance(cursor, OperationCursor):
            call = cursor.call
            arg = list(call.argument) if isinstance(call.argument, tuple) else call.argument
            ask = {"option": ordinal, "op": call.operation, "arg": arg}
            reply = yield opt, ask
            cursor = cursor.resume(kernel, reply)
        enabled, priority = cursor.value
        if enabled:
            grades.append((priority, opt))
    bank, remaining = _bank(source["order"], grades, alternatives)
    return {"status": "uncovered" if remaining else "complete", "bank": bank, "remaining": remaining}


def _answer(option, ask, alternatives):
    return dict(ask, reply=option.reply(ask["op"], ask["arg"], alternatives))


def advance(kernel, source, menu, past, fuel=None):
    """Replay the supplied prefix and spend fuel only on new menu replies.

    A prospective purchase uses the asking cut as its issuer and names the
    authorized donor via the provider fields. caseAt enumerates the coverage
    of the current option in receiving order.
    """
    sequence(past, "support strategy history")
    if fuel is not None:
        nat(fuel)
    alternatives = dict(menu["claim"]["cases"])
    election = _election(kernel, source, menu)
    journal, reply = [], None
    while True:
        try:
            option, ask = election.send(reply)
        except StopIteration as finish:
            if len(journal) < len(past):
                raise Refused("support strategy history extends past its final decision")
            return dict(finish.value, past=journal)
        offset = len(journal)
        if offset >= len(past) and fuel == 0:
            return {"status": "suspended", "past": journal, "pending": ask}
        event = _answer(option, ask, alternatives)
        if offset < len(past):
            if packed(event) != packed(past[offset]):
                raise Refused("support strategy history differs from the current menu or continuation")
        elif fuel is not None:
            fuel -= 1
        journal.append(event)
        reply = event["reply"]


def _name(option, menu):
    # A receipt identifies the historical derivation. A prospective purchase
    # identifies its provider, Ground and case even across receiver epochs.
    if option.origin is not None:
        return ["origin", option.origin]
    return ["fresh", *menu["claim"]["scope"][5:10], option.labels[0]]


def rebase(kernel, source, old_menu, past, new_menu):
    """Construct the maximal reusable prefix in the new execution order.

    Each named option may use only the ordered answers it acquired in the
    earlier execution. All requests, answers and grades are computed again
    at the destination, including any reads of ordinal or issuer epoch.
    """
    advance(kernel, source, old_menu, past, fuel=0)
    old_order = [_name(o, old_menu) for o in _options(old_menu)]
    old = {tuple(name): (i, []) for i, name in enumerate(old_order)}
    if len(old) != len(old_order):
        raise Refused("duplicate named option in the earlier menu")
    for event in past:
        old[tuple(old_order[event["option"]])][1].append(event)

    alternatives = dict(new_menu["claim"]["cases"])
    election = _election(kernel, source, new_menu)
    journal, retained, offsets = [], [], {}
    reply = None
    while True:
        try:
            option, ask = election.send(reply)
        except StopIteration as finish:
            status = finish.value
            frontier = None
            break
        name = _name(option, new_menu)
        key = tuple(name)
        previous = old.get(key)
        offset = offsets.get(key, 0)
        event = _answer(option, ask, alternatives)
        before = None
        if previous is None:
            reason = "new-option"
        elif offset >= len(previous[1]):
            reason = "new-query"
        else:
            before = previous[1][offset]
            if before["op"] != ask["op"] or packed(before["arg"]) != packed(ask["arg"]):
                reason = "changed-query"
            elif packed(before["reply"]) != packed(event["reply"]):
                reason = "changed-answer"
            else:
                retained.append({"from": previous[0], "to": ask["option"], "option": name})
                journal.append(event)
                offsets[key] = offset + 1
                reply = event["reply"]
                continue
        frontier = dict(reason=reason, option=name, before=before, after=event)
        status = {"status": "suspended", "pending": ask}
        break
    return dict(status, past=journal, transport={"retained": retained, "frontier": frontier,
                                                  "unused": len(past) - len(journal)})
