"""Interactive queries over a cut-scoped publication of a finite clock section.

inspect(position, ordinal) returns the section status and optional (truth, token).
visit(position, stepIndex) asks the receiver for a permitted (ordinal, token),
then opens its original predicate or its paid proof. Both methods take one pair.
Their primitive reads belong to the receiving QueryNetwork's cut.
"""
from calculus.authored_resident import _pair, _perform, _var
from runtime.operation_program import OperationProgram


NAT_PAIR = ("Pair", "Nat", "Nat")
OPTION_NAT = ("Pair", "Bool", "Nat")
OPTION_PAIR = ("Pair", "Bool", NAT_PAIR)
EVIDENCE = ("Pair", "Bool", OPTION_NAT)
INSPECTION = ("Pair", "Nat", EVIDENCE)
OPEN_ADDRESS = ("Pair", "Nat", ("Pair", "Nat", OPTION_NAT))
VISIT_RESULT = ("Pair", "Nat", NAT_PAIR)

# visit returns (section status, (disposition, application reply)).
NO_EVIDENCE, DECLINED, STALE, OPENED = range(4)

LEAVES = {
    "status": ("Nat", "Nat"),
    "evidence": (NAT_PAIR, EVIDENCE),
    "origin": (NAT_PAIR, OPTION_PAIR),
    "step": (("Pair", "Nat", NAT_PAIR), OPTION_NAT),
    # Selection is by exact receipt. An ordinal alone could be reused
    # by a different proof after regraft or a change of viewing cut.
    "choose": (NAT_PAIR, OPTION_PAIR),
    "open-predicate": (OPEN_ADDRESS, "Nat"),
    "open-payment": (OPEN_ADDRESS, "Nat"),
}


def _fst(value):
    return {"fst": value}


def _snd(value):
    return {"snd": value}


def _branch(test, yes, no):
    return {"if": [test, yes, no]}


def _visit():
    position, step_index = _fst(_var("cursor")), _snd(_var("cursor"))
    status = _fst(_var("first"))
    ordinal, expected = _fst(_snd(_var("choice"))), _snd(_snd(_var("choice")))
    address = _pair(position, ordinal)
    token = _snd(_snd(_var("candidate")))
    kind, root = _fst(_snd(_var("origin"))), _snd(_snd(_var("origin")))

    def finish(disposition, reply=0):
        return {"return": _pair(status, _pair(disposition, reply))}

    # A path can end before step_index. Its optional step stays in the
    # downstream address, distinct from an actual step through port root 0.
    open_at = _pair(token, _pair(root, _var("path-step")))
    def open_method(method):
        return _perform(method, open_at, "detail", finish(OPENED, _var("detail")))

    navigate = _perform("step", _pair(position, _pair(ordinal, step_index)), "path-step",
                        _branch({"eq": [kind, 0]}, open_method("open-predicate"), open_method("open-payment")))
    provenance = _perform("origin", address, "origin",
                          _branch(_fst(_var("origin")), navigate, finish(STALE)))
    check = _perform("evidence", address, "candidate",
                     _branch(_fst(_var("candidate")),
                             _branch({"eq": [token, expected]}, provenance, finish(STALE)),
                             finish(STALE)))
    choose = _perform("choose", _pair(position, status), "choice",
                      _branch(_fst(_var("choice")), check, finish(DECLINED)))

    # Acquire evidence through the frustum before calling anybody to choose.
    # A withheld evidence read parks the actual program at inspect/evidence.
    return _perform("inspect", _pair(position, 0), "first",
                    _branch(_fst(_snd(_var("first"))), choose, finish(NO_EVIDENCE)))


def source():
    """Build a QueryNetwork source; the application grants the three UI methods.

    choose((position,status)) returns (permitted,(ordinal,expectedToken)).
    open-predicate and open-payment receive (token,(originRoot,(hasStep,portRoot))).
    An unanswered choice or detail parks the continuation at that exact address.
    Opening an origin in a conflicting section preserves conflict in visit's result.
    """
    row = _var("row")
    inspect = _perform("status", _fst(row), "section-status",
                       _perform("evidence", row, "entry",
                                {"return": _pair(_var("section-status"), _var("entry"))}))
    inspect_program = OperationProgram.compile({"row": NAT_PAIR},
                                               {k: LEAVES[k] for k in ("status", "evidence")}, INSPECTION, inspect)
    imports = {k: LEAVES[k] for k in ("evidence", "choose", "origin", "step", "open-predicate", "open-payment")}
    visit_program = OperationProgram.compile({"cursor": NAT_PAIR}, {**imports, "inspect": (NAT_PAIR, INSPECTION)},
                                             VISIT_RESULT, _visit())
    return {"leaves": {k: list(sig) for k, sig in LEAVES.items()},
            "programs": [["inspect", inspect_program.source()], ["visit", visit_program.source()]]}
