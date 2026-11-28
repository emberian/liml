"""Read, repair and refute predicates as an authenticated survey gains proof occurrences."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.clock_predicate import declaration
from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import DONOR, MID, PORT, members
from examples.scoped_observation_factor import DESK, ROOTS, prepare
from examples.scoped_operation import call, var
from runtime import clock_port, json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


MIDDLE = [1, 88, 1, 88, 1, 88]
INVOLUTION = [[[1, 1], []]]


def rename(positions):
    code = var("position")
    for i, target in reversed(list(enumerate(positions))):
        if i != target:
            code = {"if": [{"eq": [var("position"), i]}, target, code]}
    return {"resident": {"return": code}}


def source():
    opt = clock_port.STATUS
    choose = (clock_port.PAIR, "Nat")
    leaves = dict(clock_port.METHODS, choose=choose)
    both = call("reconstruct", {"fst": var("positions")}, "left",
                call("reconstruct", {"snd": var("positions")}, "right",
                     {"return": {"pair": [var("left"), var("right")]}}))
    pair = OperationProgram.compile({"positions": clock_port.PAIR}, {"reconstruct": ("Nat", opt)},
                                    ("Pair", opt, opt), both)
    cell = call("cell", var("start"), "first", call("suffix", {"pair": [var("start"), 0]}, "suffix",
                {"return": {"pair": [var("first"), var("suffix")]}}))
    explains = OperationProgram.compile({"start": "Nat"}, {n: leaves[n] for n in ("cell", "suffix")},
                                        ("Pair", leaves["cell"][1], leaves["suffix"][1]), cell)
    return {"leaves": leaves, "programs": [declaration("reconstruct"), ["both", pair.source()],
                                           ["explain", explains.source()]]}


def fund(directory, *, station=MID, end=PORT):
    first, second, old = prepare(directory, middle=MIDDLE, middle_station=station, end_station=end)
    facts = ([[401, 0, k] for k in range(2)] + [[402, 0, j] for j in range(6)]
             + [[403, j, k] for j in range(6) for k in range(2)])
    with Mesh({station: members(directory)[station]}) as mesh:
        head = mesh.invoke(station, {"op": "set-scoped-authority", "branch": DESK, "ticket": old,
                                "replay_policy": policy(WEST_FACT), "live_policy": policy(*facts)})["ticket"]
    return {"first": first, "second": second, "owner": {"branch": DESK, "ticket": head, "roots": ROOTS}, "origin": 0}


def exercise(directory, survey):
    desks = members(directory)
    program = source()
    swap, keep = [1, 0], [0, 1]
    chart_axes = [
        ([1, 2, 3, 4, 5, 0], swap), ([1, 0, 3, 4, 5, 2], swap),
        ([1, 0, 2, 3, 4, 5], keep), ([0, 2, 1, 3, 4, 5], keep),
        ([3, 4, 5, 0, 1, 2], swap)]
    charts = [{"middle": rename(m), "end": rename(e)} for m, e in chart_axes]
    def view(axis, labels, equations):
        return {"world": MID, "root": 301, "axis": axis, "charts": labels, "equations": equations}
    def port(mesh, root, old, new, words, carry, predicate):
        return mesh.invoke(MID, {"op": "publish-clock-port", "root": root, "before": old, "after": new,
                                 "generators": words, "carry": {"return": carry}, "predicate": {"return": predicate}})
    def methods(item):
        return [{"query": k, "clock_port": {"world": MID, "root": item["root"], "component": k}}
                for k in clock_port.METHODS]
    def start(mesh, branch, query, arg, cut):
        return mesh.invoke(MID, {"op": "start-environment-query", "branch": branch, "source": program,
                                 "query": query, "argument": arg, "cut": cut})

    p = var("position")
    bit = {"eq": [p, 1]}
    with Mesh({MID: desks[MID]}) as mesh:
        mesh.invoke(MID, {"op": "publish-observation-game", "root": 301, "charts": charts, **survey})
        base = view("end", [0], INVOLUTION)
        six = port(mesh, 302, base, view("middle", [0], INVOLUTION), [[1]], p, bit)
        assert six["extension"]["free"] == [] and six["new_classes"] == [0, 1, 0, 1, 0, 1]
        kink = six["comparison"]["physical_square"]
        assert (kink["before_then_carry"], kink["carry_then_after"]) == (0, 2) and kink["comparison"]
        assert six["comparison"]["observable_square"] is None
        even = start(mesh, 302, "both", [2, 4], methods(six))
        assert even["value"] == [[True, False], [True, False]]
        mixed = port(mesh, 303, base, view("middle", [1], INVOLUTION), [[1]], p, bit)
        assert mixed["extension"]["free"] == [2, 3] and mixed["new_classes"] == [0, 1, 2, 3, 2, 3]
        corrected = port(mesh, 304, base, view("middle", [4], INVOLUTION), [[1]],
                         {"if": [bit, 3, 0]}, bit)
        assert corrected["comparison"]["physical_square"] is None
        assert corrected["extension"]["free"] == [1, 2, 4, 5]

        past = view("middle", [2, 3], [])
        future = view("middle", [2, 3], [[[1], []]])
        conflict = port(mesh, 305, past, future, [[1], [2]], p, {"eq": [p, 2]})
        why = conflict["extension"]
        assert why["status"] == "new-conflict" and any(cell["suffix"] for cell in why["proof"])
        nontrivial = next(i for i, cell in enumerate(why["proof"]) if cell["suffix"])
        diag = start(mesh, 305, "explain", nontrivial, methods(conflict))
        assert diag["value"][0][0] and diag["value"][1][0]
        denied = start(mesh, 306, "reconstruct", 2, methods(conflict))
        assert denied["value"] == [False, False] and all(name != "choose" for name, _ in denied["reads"])

        address, claim = clock_port.obligation(mixed, 2)
        offer = {"query": "choose", "argument": address, "claim": claim, "root": 311,
                 "clock_choice": {"world": MID, "root": 303}, "ask": {"world": DONOR, "root": 312}}
        waiting = start(mesh, 303, "both", [2, 4], [*methods(mixed), offer])
        assert waiting["pending"][-1] == ["choose", address]
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 312, "candidates": [1]})
        queued = mesh.send_environment_witness(MID, 303, waiting["ticket"])
        assert queued["world"] == DONOR and queued["caller"] == MID
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        completed = mesh.receive_environment_witness(queued)
        assert completed["value"] == [[True, True], [True, True]]
        assert [r for r in completed["reads"] if r[0] == "choose"] == [["choose", address]]
        next_addr, next_claim = clock_port.obligation(mixed, 3)
        unopened = start(mesh, 307, "reconstruct", 5, methods(mixed))
        assert unopened["pending"][-1] == ["choose", next_addr] and claim != next_claim
        # The same class number in another published interpretation cannot spend this proof.
        other_addr, other_claim = clock_port.obligation(corrected, 2)
        stale = {"query": "choose", "argument": other_addr, "claim": other_claim, "root": 311,
                 "clock_choice": {"world": MID, "root": 304}}
        try:
            start(mesh, 308, "reconstruct", 2, [*methods(corrected), stale])
        except ValueError as error:
            if "differs from" not in str(error):
                raise
        else:
            raise AssertionError("an earlier donor receipt was admitted for a different clock")
    return {"six_classes": six["new_classes"], "closed_square": kink, "old_even_values": even["value"],
            "corrected_square": corrected["comparison"], "mixed_classes": mixed["new_classes"],
            "free_choices": mixed["extension"]["free"], "bought_case": claim["cases"], "pair": completed["value"],
            "still_unanswered_class": next_addr[1], "contextual_clash": why, "resident_diagnostic": diag["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        base = Path(directory)
        print(json_words.dumps(exercise(base, fund(base)), indent=2))
