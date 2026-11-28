"""Generate ordinary recursive resident declarations for quantified changes of view.

The property and observations are imports. Run at one receiving cut so the
same property of a retained reading has the same meaning.
"""
from runtime.operation_program import OperationProgram


def _call(op, arg, name, body):
    return {"perform": {"op": op, "arg": arg, "bind": name, "then": body}}


def declarations(name, mode, predicate, *, reading="Nat", before="before", after="after", added="added", lost="lost"):
    """Define the named entry and its recursive helpers over optional typed readings.

    The public entry takes an ignored Nat argument; each internal iteration
    begins at zero. A returned Boolean certifies completion of its observed
    calculation. Unanswered imports suspend at their exact request.
    """
    if mode not in ("all", "some"):
        raise ValueError("expected all or some")
    neutral = mode == "all"
    boolean = ("Nat", "Bool")
    optional = ("Nat", ("Pair", "Bool", reading))
    index = {"param": "index"}
    answer = {"param": "answer"}
    row = {"param": "row"}
    results = []
    walkers = []
    for tag, reader in (("before", before), ("after", after), ("added", added)):
        walk = f"{name}-{tag}"
        again = _call(walk, {"add": [index, 1]}, "tail", {"return": {"param": "tail"}})
        branches = [again, {"return": False}] if neutral else [{"return": True}, again]
        visit = _call(predicate, {"snd": row}, "answer", {"if": [answer, *branches]})
        body = _call(reader, index, "row", {"if": [{"fst": row}, visit, {"return": neutral}]})
        imports = {reader: optional, predicate: (reading, "Bool"), walk: boolean}
        program = OperationProgram.compile({"index": "Nat"}, imports, "Bool", body)
        results.append([walk, program.source()])
        walkers.append(walk)
    previous, current, fresh = walkers

    def run(op):
        return _call(op, 0, "value", {"return": {"param": "value"}})

    # All old satisfied (respectively no old witness): only additions matter.
    # An old counterexample (witness) survives if the receiving view lost no class.
    reconsider = _call(lost, 0, "loss", {"if": [{"fst": {"param": "loss"}}, run(current),
                                                  {"return": not neutral}]})
    arms = [run(fresh), reconsider] if neutral else [reconsider, run(fresh)]
    body = _call(previous, 0, "answer", {"if": [answer, *arms]})
    program = OperationProgram.compile({"start": "Nat"}, {previous: boolean, current: boolean, fresh: boolean,
                                                         lost: optional}, "Bool", body)
    results.append([name, program.source()])
    return results


def partial_declarations(name, mode, predicate, *, reading="Nat", collection="after"):
    """Quantify a suffix using a complete report of the evidence at a cut.

    The predicate returns (known, truth). Unknown on one reading leaves the
    calculation free to find a decisive reading later. Withholding the entire
    predicate or collection method suspends the ordinary resident call.
    """
    if mode not in ("all", "some"):
        raise ValueError("expected all or some")
    neutral = mode == "all"
    status = ("Pair", "Bool", "Bool")
    index, row, known, tail = ({"param": key} for key in ("index", "row", "known", "tail"))

    def result(value):
        return {"return": {"pair": [value is not None, value is True]}}

    def decisive(value):
        return {"eq": [value, {"pair": [True, not neutral]}]}

    # A counterexample (or witness) settles the suffix immediately. A known
    # neutral head defers to its tail. An unknown head permits a decided
    # answer only when the tail supplies a counterexample (or witness).
    merge = {"if": [{"fst": known}, {"return": tail},
                    {"if": [decisive(tail), {"return": tail}, result(None)]}]}
    later = _call(name, {"add": [index, 1]}, "tail", merge)
    visit = _call(predicate, {"snd": row}, "known",
                  {"if": [decisive(known), result(not neutral), later]})
    body = _call(collection, index, "row", {"if": [{"fst": row}, visit, result(neutral)]})
    imports = {collection: ("Nat", ("Pair", "Bool", reading)),
               predicate: (reading, status), name: ("Nat", status)}
    program = OperationProgram.compile({"index": "Nat"}, imports, status, body)
    return [[name, program.source()]]
