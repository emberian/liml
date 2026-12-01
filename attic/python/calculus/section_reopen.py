"""An exact receipt can move in the menu. Replacing its clock route needs a grant."""
from calculus.authored_resident import _pair as pair, _perform as call, _var as var
from runtime.clock_section import METHODS, OPTION, PAIR
from runtime.operation_program import OperationProgram


HANDLE = ("Pair", "Bool", PAIR)
REQUEST = ("Pair", PAIR, "Nat")
ROUTE_REQUEST = ("Pair", "Nat", PAIR)
SELECTION = ("Pair", "Nat", PAIR)
WRITE = ("Pair", "Bool", "Nat")
ACTION = ("Pair", "Nat", OPTION)
MISSING, EXACT, REPLACED, UNAVAILABLE = range(4)


def fst(value):
    return {"fst": value}


def snd(value):
    return {"snd": value}


def declaration(name, parameter, argument_type, imports, output, body):
    prog = OperationProgram.compile({parameter: argument_type}, imports, output, body)
    return [name, prog.source()]


def source():
    leaves = {k: METHODS[k] for k in ("evidence", "basis", "seek", "reroute", "step")}
    leaves.update(saved=(PAIR, HANDLE), route=(ROUTE_REQUEST, "Nat"), action=(ACTION, WRITE))
    selection = var("selection")
    absent = {"return": pair(False, pair(0, 0))}
    evidence = var("entry")
    remember = call("evidence", selection, "entry",
                    {"if": [fst(evidence), call("basis", selection, "origin",
                            {"if": [fst(var("origin")),
                                    {"return": pair(True, pair(snd(snd(evidence)), snd(var("origin"))))}, absent]}), absent]})

    request = var("request")
    position = snd(request)
    saved = snd(var("handle"))
    token, basis = fst(saved), snd(saved)
    def result(code, selected=None):
        return {"return": pair(code, pair(0, 0) if selected is None else selected)}
    def candidates(which):
        return pair(position, pair(basis, which))
    proposed = call("reroute", candidates(var("choice")), "alternative",
                    {"if": [fst(var("alternative")), result(REPLACED, snd(var("alternative"))), result(UNAVAILABLE)]})
    consent = call("route", pair(position, pair(token, basis)), "choice", proposed)
    replace = call("reroute", candidates(0), "first",
                   {"if": [fst(var("first")), consent, result(UNAVAILABLE)]})
    seek = call("seek", pair(position, token), "exact",
                {"if": [fst(var("exact")), result(EXACT, pair(snd(var("exact")), token)), replace]})
    reopen = call("saved", fst(request), "handle", {"if": [fst(var("handle")), seek, result(MISSING)]})

    # Resolve the application’s actual action at the selected route. A caller
    # can use this (Bool, Nat) result as a stage/query guard without an adapter.
    choice = snd(var("picked"))
    decide = call("step", pair(position, pair(fst(choice), 0)), "hop",
                  call("action", pair(snd(choice), var("hop")), "decision", {"return": var("decision")}))
    reject = {"return": pair(False, 0)}
    usable = {"if": [{"eq": [fst(var("picked")), EXACT]}, True,
                     {"eq": [fst(var("picked")), REPLACED]}]}
    dispatch = call("reopen", request, "picked", {"if": [usable, decide, reject]})
    def names(keys):
        return {k: leaves[k] for k in keys}
    declarations = [
        declaration("remember", "selection", PAIR, names(("evidence", "basis")), HANDLE, remember),
        declaration("reopen", "request", REQUEST, names(("saved", "seek", "reroute", "route")), SELECTION, reopen),
        declaration("dispatch", "request", REQUEST, {**names(("step", "action")), "reopen": (REQUEST, SELECTION)},
                    WRITE, dispatch),
    ]
    return {"leaves": {k: list(v) for k, v in leaves.items()}, "programs": declarations}
