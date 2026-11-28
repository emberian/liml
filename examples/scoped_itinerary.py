"""Fly one clearance through two proof itineraries and let the resident choose its next survey.

Run with python3 examples/scoped_itinerary.py on a configured Candle host.
Case 41 has two occurrences of clearance 88. One custodian preserves their
order twice. Another swaps them twice. Each flight reads its middle choice
after both transports and requests a measurement at the resulting address.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from candle import rowmap, transport
from examples.scoped_family import CLEARANCE, FAMILY, WEST_FACT, policy, source as survey, step
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram


HOME, MID, PORT, DONOR = 71, 72, 74, 73
CASE, CATALOG = 41, 12
CASES = [[CASE, [CLEARANCE, CLEARANCE]]]
IDENTITY, SWAP = [0, 1], [1, 0]


def observer(*, presence_only=False, exit_at_zero=False):
    flight = survey()
    signature = {"survey": ("Nat", FAMILY), "measure": ("Nat", "Nat")}

    def hop(position, field):
        return {"itinerary": ["clearance", CASE, position, field]}

    if presence_only:
        result, tail = "Bool", {"return": hop(0, "present")}
    else:
        first, middle, last = (hop(i, "alternative") for i in range(3))
        path = {"pair": [first, {"pair": [middle, last]}]}
        reading = {"pair": [path, var("reading")]}
        result = ("Pair", ("Pair", "Nat", ("Pair", "Nat", "Nat")), "Nat")
        tail = call("measure", {"add": [var("clearance"), middle]}, "reading", {"return": reading})
        if exit_at_zero:
            tail = {"if": [{"eq": [middle, 0]}, {"return": {"pair": [path, var("clearance")]}}, tail]}
    body = call("survey", var("tile"), "clearance", tail)
    flight["client"]["program"] = OperationProgram.compile({"tile": "Nat"}, signature, result, body).source()
    return flight


def clearance(mesh, branch, source, grants):
    head = mesh.invoke(HOME, {"op": "start-scoped", "branch": branch, "source": source,
                              "replay_policy": grants, "live_policy": grants})
    for expected in ("asked", "asked", "answered"):
        head = step(mesh, HOME, branch, head)
        assert head["status"] == expected
    return step(mesh, HOME, branch, head)


def permission(origin=None, mapping=None):
    rule = {"ground": WEST_FACT[:2], "provider": {"world": DONOR, "root": CATALOG}, "cases": CASES}
    if origin is not None:
        rule["row_maps"] = [{"target": CASE, "origin": origin, "source": CASE, "positions": mapping}]
    return dict(policy(), proof_rules=[rule])


def members(directory):
    worker = str(native_worker())
    desks = {w: local_member(w, directory / f"{w}.sqlite") for w in (HOME, MID, PORT, DONOR)}
    for member in desks.values():
        member["argv"].extend(["--kernel", worker])
    return desks


def raw_ground(directory):
    desks = members(directory)
    with Mesh({HOME: desks[HOME]}) as mesh:
        paid = clearance(mesh, 2, observer(presence_only=True), policy(WEST_FACT))
        assert paid["status"] == "answered" and paid["event"]["proof"]["claims"] == [[CASE, *WEST_FACT]]
        done = step(mesh, HOME, 2, paid)
        assert done["status"] == "done"
        return done["event"]["value"]


def transport_here(mesh, world, branch, parked):
    query = mesh.send_scoped_transport(world, branch, parked["ticket"], WEST_FACT)
    assert not query["remote"]
    receipt = mesh.receive_scoped_transport(query)
    assert receipt["reused"] == [CASE] and not receipt["requested"]
    return receipt


def observe_choice(mesh, branch, paid):
    answered = step(mesh, PORT, branch, paid)
    assert answered["status"] == "answered"
    child = branch + 10
    edited = mesh.invoke(PORT, {"op": "fork-scoped-client", "branch": branch, "ticket": answered["ticket"],
                                "child": child, "program": observer(exit_at_zero=True)["client"]["program"],
                                "replay_policy": policy(WEST_FACT), "live_policy": policy()})
    assert edited["revision"] == answered["revision"]
    decision = step(mesh, PORT, child, edited)
    if decision["status"] == "asked":
        next_event = decision["event"]["question"]
        read = step(mesh, PORT, child, decision)
        assert read["status"] == "answered"
        child_done = step(mesh, PORT, child, read)
    else:
        next_event = None
        child_done = decision
    assert child_done["status"] == "done"

    called = step(mesh, PORT, branch, answered)
    measured = step(mesh, PORT, branch, called)
    done = step(mesh, PORT, branch, measured)
    assert [x["status"] for x in (called, measured, done)] == ["asked", "answered", "done"]
    (origin, (middle, endpoint)), reading = done["event"]["value"]
    return {"choices": [origin, middle, endpoint], "reading": reading,
            "clearance_row": answered["event"]["row"], "next_question": called["event"]["question"],
            "edited": {"next": decision["status"], "question": next_event, "result": child_done["event"]["value"]}}


def replay_trip(mesh, branch, paid, original):
    nodes = paid["proof"]["nodes"]
    assert nodes[0]["event_sha256"] == original["event_sha256"] and nodes[0]["picks"] == [0]
    first, second = (node["from"][0][2] for node in nodes[1:])
    # Close both transported proofs at the same comparison scope. The
    # original claim supplies that scope and its two equal alternatives.
    witness = paid["fact"][2]
    comparison = transport.compose(original["claim"], witness, [{"claim": paid["claim"], "proof": paid["proof"]}])
    return dict(observe_choice(mesh, branch, paid), composite=rowmap.then(first, second),
                cases=paid["claim"]["cases"], witness=witness, scoped_event=paid["event_sha256"],
                comparison_event=comparison["event_sha256"])


def run(directory):
    desks = members(directory)
    replay = policy(WEST_FACT)
    with Mesh({w: desks[w] for w in (HOME, DONOR, MID)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [CLEARANCE]})
        parked = clearance(mesh, 1, observer(), permission())
        assert parked["status"] == "family-wait" and parked["event"]["missing"] == [WEST_FACT]
        query = mesh.send_scoped_ground(HOME, 1, parked["ticket"], WEST_FACT)
        original = mesh.receive_scoped_ground(query)
        leaf = original["event_sha256"]
        routes = [(3, 5, IDENTITY), (4, 6, SWAP)]
        midway = {branch: mesh.carry_scoped(HOME, 1, 61, MID, branch, replay_policy=replay,
                                            live_policy=permission(leaf, mapping))
                  for branch, _, mapping in routes}

    # The original issuer and witness donor are offline for both map steps.
    final = {}
    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        for branch, child, mapping in routes:
            paid = transport_here(mesh, MID, branch, midway[branch])
            final[child] = mesh.carry_scoped(MID, branch, 60 + branch, PORT, child, replay_policy=replay,
                                             live_policy=permission(paid["event_sha256"], mapping))

    trips = []
    with Mesh({PORT: desks[PORT]}) as mesh:
        for _, child, _ in routes:
            paid = transport_here(mesh, PORT, child, final[child])
            trips.append(replay_trip(mesh, child, paid, original))
    return {"original_event": leaf, "trips": trips}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        directory = Path(directory)
        result = run(directory)
        result["raw_ground_has_itinerary"] = raw_ground(directory)
        print(json_words.dumps(result, indent=2))
