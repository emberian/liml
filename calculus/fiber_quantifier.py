"""Generate ordinary recursive resident declarations for quantified changes of view.

The property and observations are imports. The public entry quantifies the
whole finite fiber. Run at one
receiving cut so the same property of a retained reading has the same meaning.
"""
from runtime.operation_program import OperationProgram


def _call(op, arg, name, body):
    return {"perform": {"op": op, "arg": arg, "bind": name, "then": body}}


def declarations(name, mode, predicate, *, before="before", after="after", added="added", lost="lost"):
    """Define the named entry and its recursive helpers. Readers return an optional Nat.

    The public entry takes an ignored Nat argument; each internal iteration
    begins at zero. A returned Boolean certifies completion of its observed
    calculation. Unanswered imports suspend at their exact request.
    """
    if mode not in ("all", "some"):
        raise ValueError("expected all or some")
    neutral = mode == "all"
    boolean = ("Nat", "Bool")
    optional = ("Nat", ("Pair", "Bool", "Nat"))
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
        program = OperationProgram.compile({"index": "Nat"}, {reader: optional, predicate: boolean, walk: boolean},
                                           "Bool", body)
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
