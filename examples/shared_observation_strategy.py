"""A living UI decides which receipt to reopen by learning one shared environmental fact."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.authored_resident import _perform as call, _var as var
from examples import clock_section as sections, common_route_repair, presented_clock_port as clocks, reopen_selected_proof
from examples.scoped_itinerary import DONOR, MID, members
from runtime import json_words
from runtime.mesh import Mesh


def exercise(directory):
    desks = members(directory)
    def rpc(mesh, op, **kw):
        return mesh.invoke(MID, {"op": op, **kw})
    def quote(mesh, root, left, right):
        obligations = [{"case": n + 30, "section": 631, "position": 2, "ordinal": n, "accept": body}
                       for n, body in enumerate((left, right))]
        return rpc(mesh, "publish-section-strategy", root=root, current=671, position=2, obligations=obligations)
    def start(mesh, root, branch, catalog, **extra):
        return rpc(mesh, "start-section-strategy", root=root, branch=branch, donor={"world": DONOR, "root": catalog},
                   query="dispatch", **extra)
    def inspect(continuation):
        return call("inspect", 19, "switch", {"return": continuation})
    wants = inspect({"eq": [var("switch"), {"eq": [var("new-ordinal"), 1]}]})
    opposite = inspect({"if": [var("switch"), False, True]})
    with Mesh({MID: desks[MID]}) as mesh:
        # Every valuation has a solution, but no solution works at both values of 19.
        adaptive = quote(mesh, 680, {"return": True}, wants)
        plan = adaptive["plan"]
        assert plan["uniform"] == [] and plan["worldwise"] and plan["possible"] == [0, 1]
        assert plan["depth"] == 1 and plan["nodes"][plan["root"]]["ask"] == 19
        # Every cell is open in isolation. A single shared bit cannot simultaneously be true and false.
        impossible = quote(mesh, 681, inspect(var("switch")), opposite)
        assert impossible["plan"]["depth"] == 0 and impossible["plan"]["possible"] == []
        same = start(mesh, 681, 681, 691)
        assert same["value"] == [False, 0] and not any(k in ("inspect", "choose") for k, _ in same["reads"])
        a = start(mesh, 680, 682, 690)
        assert a["pending"][-1] == ["inspect", [adaptive["stamp"], 19]]
        parked = rpc(mesh, "seal-environment-query", branch=682, root=682, ticket=a["ticket"])
    # Reopen the same suspended source in another receiving branch with an independent donor interpretation.
    with Mesh({MID: desks[MID]}) as mesh:
        b = start(mesh, 680, 683, 691, archive=parked["archive"])
        assert b["pending"] == a["pending"]
        for writer, target, query in ((684, 686, 682), (685, 687, 683)):
            stage = {"history": 651, "level": 0, "group": 0, "key": target, "quantifier": "all", "cite": [], "query": query}
            rpc(mesh, "start", branch=writer, program=[{"stage": stage}, {"regraft": {}}])
            rpc(mesh, "grant", branch=writer, key=target)
            assert mesh.advance(MID, writer)["op"] == "stage"
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        for catalog, bits in ((690, [0, 1]), (691, [1, 0])):
            mesh.invoke(DONOR, {"op": "publish-witnesses", "root": catalog, "candidates": bits})
        paid = []
        for branch, head in ((682, a), (683, b)):
            atom = mesh.send_environment_witness(MID, branch, head["ticket"])
            waiting = mesh.receive_environment_witness(atom)
            assert waiting["pending"][-1][0] == "choose"
            assert mesh.advance(MID, branch+2)["op"] == "await-query"
            repair = mesh.send_environment_witness(MID, branch, waiting["ticket"])
            finished = mesh.receive_environment_witness(repair)
            assert all(sum(n == name for n, _ in finished["reads"]) == 1 for name in ("inspect", "choose"))
            paid.append(finished)
    with Mesh({MID: desks[MID]}) as mesh:
        writes = [mesh.advance(MID, writer)["target"] for writer in (684, 685)]
        assert [r["value"] for r in writes] == [616, 630]
        assert [r["query"]["proof"] for r in writes] == [r["proof"] for r in paid]
    return {"always_solvable": plan["worldwise"], "uniform_ranks": plan["uniform"], "worst_case_reads": plan["depth"],
            "shared_atom": 19, "written_first_hops": [x["value"] for x in writes],
            "contradiction_reads": same["reads"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        clocks.exercise(path, clocks.fund(path))
        sections.exercise(path)
        reopen_selected_proof.exercise(path)
        common_route_repair.exercise(path)
        print(json_words.dumps(exercise(path), indent=2))
