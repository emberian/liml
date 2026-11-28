"""Two survey flags keep their individual values while changing which routes share them.

Run with python3 examples/scoped_observation_join.py on a configured Candle host.
The standing clearance flag stays on route 88. The expedition flag moves
from 88 to the new route 1. Both bits refer to the same surveyed occurrence.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import WEST_FACT, policy, set_cut
from examples.scoped_itinerary import DONOR, HOME, MID, PORT, members
from examples.scoped_observation import CASE, CURRENT, OLD, prepare
from examples.scoped_operation import call, var
from examples.scoped_support_menu import grants
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram
from runtime.scoped_warrant_trace import receipt_id


def flag(route):
    return {"return": {"if": [{"eq": [var("candidate"), route]}, 1, 0]}}


def scalar(mesh, ticket, origin, root, route):
    return mesh.invoke(PORT, {"op": "publish-scoped-observation", "root": root, "branch": ticket["branch"],
                              "ticket": ticket, "fact": WEST_FACT, "source": CASE, "label": CASE,
                              "origin": origin, "before": flag(88), "after": flag(route)})


def carry(mesh, root, receiver, child, *, branch=5):
    mesh.carry_scoped(PORT, branch, root, receiver, child,
                      replay_policy=policy(WEST_FACT), live_policy=grants([CASE, CURRENT]))
    return {"world": PORT, "branch": branch, "root": root}


def parents(directory, arrived):
    desks = members(directory)
    with Mesh({w: desks[w] for w in (PORT, MID, HOME)}) as mesh:
        ticket, origin = arrived["ticket"], arrived["origin"]
        clearance = scalar(mesh, ticket, origin, 131, 88)
        first_seal = carry(mesh, 141, MID, 31)
        expedition = scalar(mesh, ticket, origin, 132, 1)
        second_seal = carry(mesh, 142, HOME, 32)
        # The archives pin two different publication times at the same parked call.
        for root, expected in ((141, [131]), (142, [131, 132])):
            archive = mesh.invoke(PORT, {"op": "root-info", "root": root})["archive"]
            assert [number for number, _ in archive["observations"]] == expected
        reopened = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": 5})
        assert reopened["ticket"] == ticket == clearance["ticket"] == expedition["ticket"]
        return [{"publication": clearance, "seal": first_seal}, {"publication": expedition, "seal": second_seal}]


def assemble(directory, ticket, readings):
    desks = members(directory)
    with Mesh({w: desks[w] for w in (PORT, MID)}) as mesh:
        item = mesh.invoke(PORT, {"op": "publish-scoped-observation-join", "root": 143, "branch": 5,
                                 "ticket": ticket, "parents": readings})
        seal = carry(mesh, 144, MID, 33)
        assert mesh.invoke(PORT, {"op": "reopen-scoped", "branch": 5})["ticket"] == ticket
    return {"observation": item, "seal": seal}


def refused(mesh, world, request, reason):
    try:
        mesh.invoke(world, request)
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise AssertionError(f"missing refusal for {reason!r}")


def import_second(directory, joined, second):
    desks = members(directory)
    with Mesh({MID: desks[MID]}) as mesh:
        refused(mesh, MID, dict(joined, op="verify-scoped-observation-join"), "seal")
    with Mesh({w: desks[w] for w in (PORT, MID)}) as mesh:
        assert carry(mesh, second["seal"]["root"], MID, 32) == second["seal"]


def mixed_epoch(directory, first):
    desks = members(directory)
    with Mesh({w: desks[w] for w in (PORT, HOME)}) as mesh:
        parked = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": 5})
        changed = set_cut(mesh, PORT, 5, parked, policy(WEST_FACT), grants([CASE, CURRENT]))
        old = first["publication"]
        later = scalar(mesh, changed["ticket"], old["origin"], 145, 1)
        alternate = {"publication": later, "seal": carry(mesh, 146, HOME, 34)}
        assert later["origin"] == old["origin"] and later["ticket"]["epoch"] == old["ticket"]["epoch"] + 1
        request = {"op": "publish-scoped-observation-join", "branch": 5, "root": 147,
                   "ticket": changed["ticket"], "parents": [first, alternate]}
        refused(mesh, PORT, request, "different source or receiving occurrences")


def mixed_origins(directory, first_id):
    # Reopen the original, still parked survey and buy the same clearance
    # again after HOME withdraws and regrants its authority.
    desks = members(directory)
    with Mesh({w: desks[w] for w in (HOME, DONOR, PORT)}) as mesh:
        parked = mesh.invoke(HOME, {"op": "reopen-scoped", "branch": 1})
        closed = set_cut(mesh, HOME, 1, parked, policy(WEST_FACT), policy())
        open_again = set_cut(mesh, HOME, 1, closed, policy(WEST_FACT), grants([CASE, OLD]))
        purchase = mesh.receive_scoped_ground(mesh.send_scoped_ground(HOME, 1, open_again["ticket"], WEST_FACT))
        assert purchase["status"] == "ground-admitted"
        carried = mesh.carry_scoped(HOME, 1, 161, PORT, 51, replay_policy=policy(WEST_FACT),
                                    live_policy=grants([CASE, CURRENT]))
        records = mesh.invoke(HOME, {"op": "root-info", "root": 161})["archive"]["ground_origins"]
        old, new = sorted(records, key=lambda r: r["ticket"]["epoch"])
        ids = [receipt_id(old), receipt_id(new)]
        assert ids[0] == first_id and ids[0] != ids[1]
        assert old["proof"]["event_sha256"] != new["proof"]["event_sha256"] == purchase["event_sha256"]

        ticket = carried["ticket"]
        left, right = (scalar(mesh, ticket, origin, root, 1) for origin, root in zip(ids, (163, 164)))
        for field in ("old_pairs", "new_pairs", "ticket", "fact", "claim", "rule", "source", "label", "before", "after"):
            assert left[field] == right[field]
        assert left["source_ticket"]["epoch"] == 0 and right["source_ticket"]["epoch"] == 2
        seal = carry(mesh, 165, HOME, 55, branch=51)
        parents = [{"publication": item, "seal": seal} for item in (left, right)]
        refused(mesh, PORT, {"op": "publish-scoped-observation-join", "root": 166, "branch": 51,
                             "ticket": ticket, "parents": parents}, "different source or receiving occurrences")
    return ids


def fallback_source():
    option = ["Pair", "Bool", "Nat"]
    methods = {"lift": [["Pair", "Nat", "Nat"], option]}
    # The planner seeks an image of its preferred route. On failure it asks
    # for its fallback route at the same surveyed occurrence in both readers.
    route = var("route")
    fallback = call("lift", {"pair": [{"add": [route, 1]}, 0]}, "second", {"return": var("second")})
    choose = call("lift", {"pair": [route, 0]}, "first",
                  {"if": [{"fst": var("first")}, {"return": var("first")}, fallback]})
    program = OperationProgram.compile({"route": "Nat"}, methods, option, choose)
    return {"leaves": methods, "programs": [["choose-route", program.source()]]}


def verify_and_query(directory, joined):
    desks = members(directory)
    with Mesh({MID: desks[MID]}) as mesh:
        verified = mesh.invoke(MID, dict(joined, op="verify-scoped-observation-join"))
        method = {"publication": joined["observation"], "seal": joined["seal"], "component": "lift"}
        pilot = mesh.invoke(MID, {"op": "start-environment-query", "branch": 35, "query": "choose-route",
                                 "source": fallback_source(), "argument": 0,
                                 "cut": [{"query": "lift", "observation": method}]})
        assert pilot["status"] == "done" and pilot["reads"] == [["lift", [0, 0]], ["lift", [1, 0]]]
        return verified, pilot["value"]


def lifts(parent):
    """Each old occurrence can use the new positions with the same reading."""
    return [[i for i, (_, after) in enumerate(parent["new_pairs"]) if before == after]
            for _, before in parent["old_pairs"]]


def report(readings, joined, verified, choice, rejected_origins):
    item = joined["observation"]
    certificate = item["certificate"]
    marginals = [entry["publication"] for entry in readings]
    return {"old": [value for _, value in item["old_pairs"]], "new": [value for _, value in item["new_pairs"]],
            "added": certificate["added"], "lost": certificate["lost"],
            "marginals": [[m["certificate"]["added"], m["certificate"]["lost"]] for m in marginals],
            "single_lifts": [lifts(m) for m in marginals],
            "choice": choice, "verified": verified, "certificate": certificate["event_sha256"],
            "rejected_origins": rejected_origins}


def run(directory):
    arrived = prepare(directory)
    readings = parents(directory, arrived)
    joined = assemble(directory, arrived["ticket"], readings)
    import_second(directory, joined, readings[1])
    mixed_epoch(directory, readings[0])
    verified, choice = verify_and_query(directory, joined)
    rejected_origins = mixed_origins(directory, arrived["origin"])
    return report(readings, joined, verified, choice, rejected_origins)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
