"""A parked query requests the missing witness rows and checks the response after a restart."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.query_candle_leaf import source as citation_client
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram


def source():
    code = citation_client()
    nn, nb = ["Nat", "Nat"], ["Nat", "Bool"]
    code["leaves"].update({"at-gate": nb, "next-gate": nn})
    code["programs"][0][1]["cite"] = "walk"
    code["programs"][1][1]["cite"] = "walk"
    descend = call("next-gate", var("desk"), "next",
                   call("walk", var("next"), "value", {"return": var("value")}))
    stop = call("clearance", var("desk"), "witness", {"return": var("witness")})
    walk = OperationProgram.compile({"desk": "Nat"}, {"next-gate": nn, "at-gate": nb, "walk": nn,
                                     "clearance": nn}, "Nat",
                                    call("at-gate", var("desk"), "here", {"if": [var("here"), stop, descend]}))
    code["programs"].append(["walk", walk.source()])
    return code


def run(directory):
    owner, donor, branch = 29, 17, 1
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (owner, donor)}
    routing = [["at-gate", 7, 21, 0], ["next-gate", 7, 22, 0], ["at-gate", 1, 23, 0]]
    case_a, case_b = [41, [7, 8, 7]], [53, [9, 7]]
    widened = [91, [8, 7, 99, 7]]
    previous = {"scope": [owner, 1], "cases": [case_a]}
    grown = {"scope": [owner, 2], "cases": [widened, case_b]}

    def route(target, root, carry=None, maps=None):
        row = {"query": "clearance", "argument": 1, "root": root, "claim": target,
               "ask": {"world": donor, "root": 1}}
        if carry is not None:
            row["carry"] = carry
        if maps is not None:
            row["row_maps"] = maps
        return [*routing, row]

    def renew(mesh, head, cut):
        return mesh.invoke(owner, {"op": "renew-environment-query", "branch": branch,
                                  "ticket": head["ticket"], "cut": cut})

    def question(mesh, head):
        return mesh.invoke(owner, {"op": "question-environment-query", "branch": branch, "ticket": head["ticket"]})

    with Mesh(members) as mesh:
        mesh.invoke(donor, {"op": "publish-witnesses", "root": 1, "candidates": [9, 7]})
        for (_, arg, root, method), value in zip(routing, [0, 1, 1]):
            mesh.invoke(owner, {"op": "publish", "root": root, "entries": [[method, arg, value]]})
        first_cut = route(previous, 10)
        folded = mesh.invoke(owner, {"op": "start-environment-query", "source": source(), "branch": branch,
                                    "query": "review", "argument": 7, "stage": 3, "cut": first_cut})
        assert folded["frontier"] == "unfold" and folded["pending"][-1] == ["walk", 1]
        pending = mesh.invoke(owner, {"op": "renew-environment-query", "branch": branch,
                                     "ticket": folded["ticket"], "stage": 4, "cut": first_cut})
        assert pending["pending"][-1] == ["clearance", 1]
        assert [2, "walk", 7, 2] in pending["reused"]
        issued = mesh.send_environment_witness(owner, branch, pending["ticket"])

    with Mesh(members) as mesh:
        first = mesh.receive_environment_witness(issued)
        assert mesh.receive_environment_witness(issued) == dict(first, duplicate=True)
        first_statement, first_proof = first["value"]
        historical = mesh.invoke(owner, {"op": "root-info", "root": 10})
        assert historical["witness"] == 7
        # Rename the old case and preserve both occurrences of 7 at the
        # receiver's chosen positions. The other target case needs a donor.
        maps = [{"origin": historical["certificate"]["event_sha256"], "source": 41,
                 "target": 91, "positions": [3, 0, 1]}]
        extending = renew(mesh, first, route(grown, 11, 10, maps))
        current_question = question(mesh, extending)["question"]
        assert current_question["candidate"] == 7 and current_question["claim"]["cases"] == [case_b]
        delayed = mesh.send_environment_witness(owner, branch, extending["ticket"])

        # A different cut retires this exact route before the donor's proof arrives.
        rotated = dict(grown, scope=[owner, 3])
        current = renew(mesh, extending, route(rotated, 12, 10, maps))
        try:
            mesh.receive_environment_witness(delayed)
        except ValueError as error:
            assert "addressed current query" in str(error)
        else:
            raise AssertionError("a reply for the old cut settled at a different one")
        assert mesh.invoke(owner, {"op": "root-info", "root": 11}) is None
        active = mesh.send_environment_witness(owner, branch, current["ticket"])

    with Mesh(members) as mesh:
        settled = mesh.receive_environment_witness(active)
        new_statement, new_proof = settled["value"]
        assert new_statement == first_statement and new_proof != first_proof
        grown_root = mesh.invoke(owner, {"op": "root-info", "root": 12})
        assert grown_root["claim"] == rotated and grown_root["witness"] == 7
        assert len(grown_root["certificate"]["nodes"]) == 3
        assert grown_root["certificate"]["nodes"][-1]["from"][0] == [0, 0, [3, 0, 1]]

    with Mesh({owner: members[owner]}) as mesh:
        # All rows are already covered, even in a new order and scope.
        moved = {"scope": [owner, 4], "cases": [case_b, widened]}
        held = renew(mesh, settled, route(moved, 13, 12))
        assert question(mesh, held)["local"]
        local = mesh.send_environment_witness(owner, branch, held["ticket"])
        final = mesh.receive_environment_witness(local)
        assert final["value"][0] == first_statement and final["value"][1] != new_proof
        assert mesh.receive_environment_witness(local) == dict(final, duplicate=True)

    with Mesh(members) as mesh:
        impossible = {"scope": [owner, 5], "cases": [*moved["cases"], [67, [9]]]}
        blocked = renew(mesh, final, route(impossible, 14, 13))
        request = mesh.send_environment_witness(owner, branch, blocked["ticket"])
        refusal = mesh.receive_environment_witness(request)
        assert refusal["offer"] == "unavailable" and refusal["ticket"] == blocked["ticket"]
        assert refusal["pending"] == blocked["pending"]
    return {"picked_witness": 7, "growth_requested": [r[0] for r in current_question["claim"]["cases"]],
            "carried_case": [case_a[0], widened[0]], "carried_occurrences": maps[0]["positions"],
            "retained_statement": f"{first_statement:064x}",
            "old_proof": f"{first_proof:064x}", "grown_proof": f"{new_proof:064x}",
            "covered_cut_settled_with_donor_offline": True, "incompatible_growth": refusal["offer"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
