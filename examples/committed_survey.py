"""Fork a real sealed survey commitment and recheck its callbacks after a chart change."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import MID, members
from examples.scoped_observation_factor import BASE, DESK, EXTRA, ROOTS, prepare
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh
from runtime.observation_arena import GATE, METHODS, OPTION
from runtime.operation_program import OperationProgram


def source():
    leaves = dict(METHODS, saved=("Nat", OPTION), question=("Nat", "Nat"))
    choose = call("select", var("start"), "answer", {"return": var("answer")})
    commit = OperationProgram.compile({"start": "Nat"}, {"select": METHODS["select"]}, OPTION, choose)
    handle = {"snd": var("old")}

    cover = call("survives", handle, "safe", {"return": var("safe")})
    challenge = call("question", 0, "k", call("challenge", {"pair": [handle, var("k")]},
                                            "reply", {"return": var("reply")}))
    pair = ("Pair", "Nat", "Nat")
    missing = {"pair": [False, {"pair": [0, 0]}]}
    # Retain the intermediate occurrence as well as the endpoint of a round trip.
    def position(option):
        return {"snd": {"snd": var(option)}}
    back = call("backward", {"pair": [0, {"snd": var("away")}]}, "back",
                {"return": {"pair": [{"fst": var("back")}, {"pair": [position("away"), position("back")]}]}})
    itinerary = call("forward", {"pair": [0, handle]}, "away",
                     {"if": [{"fst": var("away")}, back, {"return": missing}]})
    def with_history(imports, result, body, empty):
        resume = call("saved", 0, "old", {"if": [{"fst": var("old")}, body, {"return": empty}]})
        return OperationProgram.compile({"start": "Nat"}, {key: leaves[key] for key in ("saved", *imports)},
                                        result, resume).source()

    return {"leaves": leaves, "programs": [
        ["commit", commit.source()], ["coverage", with_history(["survives"], "Bool", cover, False)],
        ["serve", with_history(["question", "challenge"], GATE, challenge, {"pair": [False, False]})],
        ["itinerary", with_history(["forward", "backward"], ("Pair", "Bool", pair), itinerary, missing)]]}


def exercise(directory, first, second, ticket):
    desks = {MID: members(directory)[MID]}
    # The program can inspect concrete route names before declaring which
    # names its downstream observer may exchange.
    exchange = {"return": {"if": [{"eq": [var("candidate"), 88]}, 0, 1]}}
    symmetric = [{"middle": {"resident": exchange}, "end": {"resident": {"return": var("position")}}}]
    all_grants = [*BASE, EXTRA, [403, 1, 0]]
    program = source()

    def recut(mesh, head, facts):
        return mesh.invoke(MID, {"op": "set-scoped-authority", "branch": DESK, "ticket": head,
                                "replay_policy": policy(WEST_FACT), "live_policy": policy(*facts)})["ticket"]

    def publish(mesh, root, head, charts):
        return mesh.invoke(MID, {"op": "publish-observation-game", "root": root,
                                 "owner": {"branch": DESK, "ticket": head, "roots": ROOTS},
                                 "first": first, "second": second, "origin": 0, "charts": charts})

    def cut(root, historical=None):
        methods = [{"query": component, "survey_game": {"world": MID, "root": root, "component": component}}
                   for component in METHODS]
        if historical is not None:
            methods.append({"query": "saved", "historical": historical})
        return methods

    def start(mesh, branch, name, argument, pins, **extra):
        return mesh.invoke(MID, {"op": "start-environment-query", "branch": branch, "source": program,
                                 "query": name, "argument": argument, "cut": pins, **extra})

    def renew(mesh, prior, pins):
        t = prior["ticket"]
        return mesh.invoke(MID, {"op": "renew-environment-query", "branch": t["branch"],
                                 "ticket": t, "cut": pins})

    with Mesh(desks) as mesh:
        funded = recut(mesh, ticket, all_grants)
        ordinary = publish(mesh, 251, funded, [])
        selected = start(mesh, 251, "commit", 0, cut(251))
        present, (scope, j) = selected["value"]
        assert present and j in (0, 1) and scope == int(ordinary["scope"], 16)
        mesh.invoke(MID, {"op": "seal-environment-query", "branch": 251, "ticket": selected["ticket"], "root": 252})
        pin = {"world": MID, "root": 252, "proof": selected["proof"]}
        swapped = publish(mesh, 253, funded, symmetric)
        fresh = start(mesh, 252, "commit", 0, cut(253))
        assert not fresh["value"][0] and 0 not in swapped["solution"]["winning"]

        parked = start(mesh, 253, "serve", 0, cut(253, pin))
        assert parked["status"] == "pending" and parked["pending"][-1] == ["question", 0]
        suspended = mesh.invoke(MID, {"op": "seal-environment-query", "branch": 253,
                                      "ticket": parked["ticket"], "root": 255})
    with Mesh(desks) as mesh:
        # The two children reopen precisely the same suspended call. Only
        # the question granted by their receiver changes between openings.
        coverage = start(mesh, 256, "coverage", 0, cut(253, pin))
        itinerary = start(mesh, 257, "itinerary", 0, cut(253, pin))
        assert itinerary["value"] == [True, [1 - j, j]]
        probes = []
        for k in (0, 1):
            mesh.invoke(MID, {"op": "publish", "root": 260 + k, "entries": [[1, 0, k]]})
            pins = [*cut(253, pin), ["question", 0, 260 + k, 1]]
            probes.append(start(mesh, 254 + k, "serve", 0, pins, archive=suspended["archive"]))
        assert coverage["value"] is True and all(p["value"] == [True, True] for p in probes)
        assert all(p["reused"] for p in probes)
        remaining = [g for g in all_grants if g != [ROOTS["first"], 0, j]]
        new_ticket = recut(mesh, funded, remaining)
        try:
            renew(mesh, probes[0], [*cut(253, pin), ["question", 0, 260, 1]])
        except ValueError as error:
            if "changed cut" not in str(error):
                raise
        else:
            raise AssertionError("a stale survey owner ticket was reused")
        try:
            publish(mesh, 254, new_ticket, symmetric)
        except ValueError as error:
            if "chart" not in str(error):
                raise
        else:
            raise AssertionError("the exchanged grants ceased to be a lawful chart")
        current = publish(mesh, 254, new_ticket, [])
        denied = renew(mesh, probes[0], [*cut(254, pin), ["question", 0, 260, 1]])
        incomplete = renew(mesh, coverage, cut(254, pin))
        replacement = renew(mesh, fresh, cut(254))
        assert denied["value"] == [False, False] and incomplete["value"] is False
        assert replacement["value"] == [True, [scope, 1 - j]]
        withheld = renew(mesh, denied, cut(254))
        assert withheld["pending"][-1] == ["saved", 0]
    assert ordinary["scope"] == swapped["scope"] == current["scope"]
    return {"committed_middle": j, "suspended_on": parked["pending"][-1],
            "fresh_choice_after_swap": fresh["value"][0],
            "moved_choices": next(row for row in swapped["solution"]["losses"] if row["state"] == 0),
            "committed_coverage": coverage["value"], "itinerary": itinerary["value"][1],
            "forked_replies": [p["value"] for p in probes],
            "after_revoke": denied["value"], "new_middle": replacement["value"][1][1],
            "withheld_history": withheld["pending"][-1]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        base = Path(directory)
        print(json_words.dumps(exercise(base, *prepare(base)), indent=2))
