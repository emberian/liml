"""Pull a paid environmental fact through two resident observation programs."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.authored_resident import _perform as call, _var as var
from calculus.section_reopen import declaration
from examples import clock_section as sections, common_route_repair, presented_clock_port as clocks
from examples import reopen_selected_proof, shared_observation_strategy
from examples.scoped_itinerary import DONOR, MID, members
from runtime import json_words, section_repair
from runtime.mesh import Mesh


def exercise(directory):
    desks = members(directory)
    def rpc(mesh, op, **kw):
        return mesh.invoke(MID, {"op": op, **kw})
    def paid(mesh, target):
        effect = rpc(mesh, "target", key=target)
        seal = rpc(mesh, "root-info", root=effect["query"]["seal"])
        read, = [r for r in seal["archive"]["nodes"] if r["name"] == "inspect"]
        return {"atom": read["input"][1], "receipt": read["origin"][1]}
    def change(mesh, root, old, via, *receipts):
        return rpc(mesh, "refoliate-section-strategy", root=root, previous=old, via=via, preserve=list(receipts))
    def start(mesh, item, branch, donor):
        return rpc(mesh, "start-section-strategy", root=item["root"], branch=branch,
                   donor={"world": DONOR, "root": donor}, query="dispatch")
    def return_bit(name):
        return {"return": var(name)}
    conjunction = call("inspect", 23, "x", {"if": [var("x"), call("inspect", 29, "y", return_bit("y")), {"return": False}]})
    twist = call("inspect", 31, "z", {"return": {"if": [{"eq": [var("atom"), 23]}, var("z"),
                                                          {"if": [var("z"), False, True]}]}})
    with Mesh({MID: desks[MID]}) as mesh:
        receipts = [paid(mesh, key) for key in (686, 687)]
        for root, body in ((700, conjunction), (701, twist)):
            rpc(mesh, "publish-section-interpretation", root=root, body=body)
        earlier = change(mesh, 702, 680, [700], receipts[1])
        assert earlier["domain"] == {"observables": [23, 29], "total_worlds": 4, "compatible_worlds": 1}
        assert earlier["plan"]["depth"] == 2 and earlier["plan"]["possible"] == [1]
        # Old true means x and y. Interpreting those as z and not-z leaves no possible receiving world.
        dead = change(mesh, 703, 702, [701])
        fused = change(mesh, 704, 680, [700, 701], receipts[1])
        assert dead["domain"]["compatible_worlds"] == 0 and dead["plan"]["depth"] == 0
        assert dead["domain"] == fused["domain"] and dead["plan"] == fused["plan"]
        # The other fork paid false at the very same old address.
        live = change(mesh, 705, 680, [700, 701], receipts[0])
        assert live["domain"]["compatible_worlds"] == live["domain"]["total_worlds"]
        assert live["plan"]["depth"] == 0 and live["plan"]["uniform"] == [0]
        refusal = start(mesh, dead, 706, 690)
        assert refusal["value"] == [False, 0] and [k for k, _ in refusal["reads"]] == ["resolve"]
        guaranteed = start(mesh, live, 707, 690)
        parked = start(mesh, earlier, 708, 691)
        assert guaranteed["pending"][-1][0] == "choose"
        assert parked["pending"][-1] == ["inspect", [earlier["stamp"], 23]]
        # Two preparations induce identical predicates but have different intermediate cuts.
        leaves = {"cut": ("Nat", section_repair.HOP)}
        program = declaration("where", "n", "Nat", leaves, section_repair.HOP,
                              call("cut", var("n"), "entry", return_bit("entry")))
        for root, branch, expected in ((703, 709, [True, [MID, 702]]), (704, 710, [False, [0, 0]])):
            query = rpc(mesh, "start-environment-query", branch=branch, source={"leaves": leaves, "programs": [program]},
                        query="where", argument=1, cut=[{"query": "cut", "section_strategy": {
                            "world": MID, "root": root, "method": "cut"}}])
            assert query["value"] == expected
    def finish(mesh, channel, result):
        return mesh.receive_environment_witness(mesh.send_environment_witness(MID, channel, result["ticket"]))
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        accepted = finish(mesh, 707, guaranteed)
        assert accepted["value"] == [True, 616]
        second = finish(mesh, 708, parked)
        assert second["pending"][-1] == ["inspect", [earlier["stamp"], 29]]
        needs_rank = finish(mesh, 708, second)
        assert needs_rank["pending"][-1][0] == "choose"
        rechecked = finish(mesh, 708, needs_rank)
        assert rechecked["value"] == [True, 630]
    return {"carried_readings": [False, True], "conjunction_worlds": earlier["domain"],
            "after_alias_and_flip": [live["domain"], dead["domain"]], "same_plan_different_cuts": [703, 704],
            "reopened_first_hops": [accepted["value"][1], rechecked["value"][1]]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        clocks.exercise(path, clocks.fund(path))
        sections.exercise(path)
        reopen_selected_proof.exercise(path)
        common_route_repair.exercise(path)
        shared_observation_strategy.exercise(path)
        print(json_words.dumps(exercise(path), indent=2))
