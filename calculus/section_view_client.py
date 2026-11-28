"""Authored methods for an audience's local view of a section.

row(i) reads the i-th published alias and its aggregate reading. inspect(alias)
reads that value directly. visit(alias) opens an explicitly published detail
handle. act(alias) asks the application for its separately admitted answer.
All addresses and callback replies are supplied at the receiving cut.
"""

from calculus.authored_resident import _pair, _perform, _var
from runtime.operation_program import OperationProgram


OPTION_NAT = ("Pair", "Bool", "Nat")
NAT_PAIR = ("Pair", "Nat", "Nat")
ROW = ("Pair", "Bool", NAT_PAIR)

LEAVES = {
    "slot": ("Nat", OPTION_NAT),
    "reading": ("Nat", "Nat"),
    "origin": ("Nat", OPTION_NAT),
    "step": (NAT_PAIR, OPTION_NAT),
    "details": ("Nat", "Nat"),
    "app-action": ("Nat", OPTION_NAT),
}


def source():
    """Build a portable QueryNetwork source.

    Reading codes are 0 withheld/unsupported, 1 unknown, 2 false, 3 true,
    and 4 conflict. A missing primitive answer suspends its caller. A closed
    (False, 0) is an explicit absence or refusal. The optional step leaf can
    be read by (local alias, public step index).

    A detail handle grants an address for details(handle). An application
    independently supplies app-action(alias) as (admitted, public reply).
    That leaf reports the application's own decision. The application retains
    responsibility for authorizing and performing any write.
    """
    alias = _var("alias")
    entry = _var("entry")
    absent = {"return": _pair(False, 0)}

    inspect = _perform("reading", alias, "code", {"return": _var("code")})
    row = _perform("slot", _var("index"), "entry", {"if": [
        {"fst": entry},
        _perform("inspect", {"snd": entry}, "code",
                 {"return": _pair(True, _pair({"snd": entry}, _var("code")))}),
        {"return": _pair(False, _pair(0, 0))},
    ]})
    visit = _perform("origin", alias, "handle", {"if": [
        {"fst": _var("handle")},
        _perform("details", {"snd": _var("handle")}, "reply",
                 {"return": _pair(True, _var("reply"))}),
        absent,
    ]})
    act = _perform("inspect", alias, "code", {"if": [
        {"eq": [_var("code"), 0]},
        absent,
        _perform("app-action", alias, "decision", {"return": _var("decision")}),
    ]})

    signatures = dict(LEAVES)
    declarations = []
    for name, parameter, result, calls, body in (
        ("inspect", "alias", "Nat", ("reading",), inspect),
        ("row", "index", ROW, ("slot", "inspect"), row),
        ("visit", "alias", OPTION_NAT, ("origin", "details"), visit),
        ("act", "alias", OPTION_NAT, ("inspect", "app-action"), act),
    ):
        program = OperationProgram.compile({parameter: "Nat"},
                                           {op: signatures[op] for op in calls}, result, body)
        declarations.append([name, program.source()])
        signatures[name] = ("Nat", result)
    return {"leaves": {name: list(sig) for name, sig in LEAVES.items()}, "programs": declarations}
