"""A living query transports a selected route and checks newly observed readings."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.fiber_quantifier import declarations
from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import DONOR, MID, PORT, members
from examples.scoped_observation import CASE, CURRENT, prepare, publish
from examples.scoped_operation import call, var
from examples.scoped_support_menu import grants
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


SEAL = {"world": PORT, "branch": 5, "root": 63}
REPLY = ["Pair", "Bool", "Nat"]


def source():
    word = ("Nat", "Nat")
    read = ("Nat", REPLY)
    methods = {key: read for key in ("before", "after", "lost", "added", "route-number")}
    methods["lift"] = (["Pair", "Nat", "Nat"], REPLY)
    methods["permit"] = word
    approve = call("permit", var("reading"), "stamp", {"return": {"eq": [var("stamp"), var("reading")]}})
    programs = [["approved", OperationProgram.compile({"reading": "Nat"}, {"permit": word}, "Bool", approve).source()]]
    programs.extend(declarations("may-use-every-reading", "all", "approved"))
    # The pilot can choose any member of a matching output class. Ask for its
    # underlying route only after the selected occurrence's correspondence is known.
    pick = call("lift", var("selection"), "cell", {"if": [
        {"fst": var("cell")},
        call("route-number", {"snd": var("cell")}, "route", {"return": var("route")}),
        {"return": {"pair": [False, 0]}}]})
    pilot = OperationProgram.compile({"selection": ["Pair", "Nat", "Nat"]},
                                     {"lift": methods["lift"], "route-number": read}, REPLY, pick)
    programs.append(["move-route", pilot.source()])
    return {"leaves": methods, "programs": programs}


def install_observations(directory):
    readouts = publish(directory, prepare(directory))
    desks = members(directory)
    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        mesh.carry_scoped(PORT, 5, SEAL["root"], MID, 7, replay_policy=policy(WEST_FACT),
                          live_policy=grants([CASE, CURRENT]))
    return readouts


def run_at_receiver(directory, readouts):
    desks = members(directory)
    program = source()
    def methods(item):
        return [{"query": name, "observation": {"publication": item, "seal": SEAL, "component": component}}
                for name, component in (("before", "before"), ("after", "after"), ("added", "added"),
                                        ("lost", "lost"), ("lift", "lift"), ("route-number", "after-alternative"))]
    permissions = [["permit", reading, 110 + i, 2] for i, reading in enumerate((9, 96))]
    first_cut = methods(readouts["renumbered"]) + permissions
    changed = readouts["epoch-priced"]
    new_method = methods(changed)
    claim = {"scope": [MID, 19, *[int(changed["certificate"]["event_sha256"][i:i+16], 16)
                                  for i in range(0, 64, 16)]], "cases": [[10, [10]]]}
    offer = {"query": "permit", "argument": 10, "root": 119, "claim": claim, "ask": {"world": DONOR, "root": 19}}
    changed_cut = [*new_method, *permissions, offer]

    def start(mesh, branch, query, arg, cut):
        return mesh.invoke(MID, {"op": "start-environment-query", "branch": branch, "source": program,
                                 "query": query, "argument": arg, "stage": 6, "cut": cut})
    def renew(mesh, branch, head, cut):
        return mesh.invoke(MID, {"op": "renew-environment-query", "branch": branch, "ticket": head["ticket"], "cut": cut})

    with Mesh({MID: desks[MID]}) as mesh:
        for _, n, root, tag in permissions:
            mesh.invoke(MID, {"op": "publish", "root": root, "entries": [[tag, n, n]]})
        active = start(mesh, 21, "may-use-every-reading", 0, first_cut)
        assert active["status"] == "done" and active["value"] is True
        assert ["added", 0] in active["reads"] and ["after", 0] not in active["reads"]
        pilot = start(mesh, 22, "move-route", [0, 0], first_cut)
        assert pilot["value"] == [True, 1]  # Route 7 transported to route 1.
        stranded = renew(mesh, 22, pilot, changed_cut)
        assert stranded["status"] == "done" and stranded["value"] == [False, 0]
        assert ["route-number", 0] not in stranded["reads"]
        pending = renew(mesh, 21, active, changed_cut)
        assert pending["status"] == "pending" and pending["pending"][-1] == ["permit", 10]
        assert ["after", 0] not in pending["reads"]

    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 19, "candidates": [10]})
        ticket = mesh.send_environment_witness(MID, 21, pending["ticket"])
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        completed = mesh.receive_environment_witness(ticket)
        assert completed["status"] == "done" and completed["value"] is True
        assert ["added", 1] in completed["reads"] and ["after", 0] not in completed["reads"]
    with Mesh({MID: desks[MID]}) as mesh:
        # Withholding interpretation of P(10) at the next cut parks the authored
        # quantifier, even though the reader theorem is still locally verifiable.
        withheld = renew(mesh, 21, completed, [*new_method, *permissions])
        assert withheld["pending"][-1] == ["permit", 10]
    return {"renumbered_readings": readouts["renumbered"]["new_pairs"], "lifted_route": pilot["value"],
            "epoch_changed_readings": changed["new_pairs"], "old_route_still_lifts": stranded["value"],
            "new_obligation": pending["pending"][-1], "asked_cases": claim["cases"],
            "final_read": completed["value"], "withheld": withheld["pending"][-1]}


def run(directory):
    return run_at_receiver(directory, install_observations(directory))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
