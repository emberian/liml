"""Renew a restarted recursive reviewer with a finite proof, an unfolding, and its current cut."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.recursive_environment import source as delegation
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram


def source():
    code = delegation()
    code["leaves"]["approve"] = ["Nat", "Bool"]
    refs = ["Pair", "Nat", "Nat"]
    code["programs"].extend([["decision-statement", {"cite": "dispatch", "observe": "statement"}],
                             ["decision-proof", {"cite": "dispatch", "observe": "proof"}]])
    reviewer = OperationProgram.compile(
        {"desk": "Nat"}, {"decision-statement": ["Nat", refs], "decision-proof": ["Nat", refs],
                          "approve": ["Nat", "Bool"]}, ["Pair", "Nat", "Bool"],
        call("decision-statement", var("desk"), "claim",
             call("decision-proof", var("desk"), "reason",
                  call("approve", {"snd": var("reason")}, "allow",
                       {"return": {"pair": [{"snd": var("claim")}, var("allow")]}}))))
    code["programs"].append(["review-request", reviewer.source()])
    return code


def run(directory):
    west, east = 17, 29
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (west, east)}

    def pin(mesh, world, root, op, arg, value):
        mesh.invoke(world, {"op": "publish", "root": root, "entries": [[0, arg, int(value)]]})
        return [op, arg, root, 0]

    def controls(mesh, world, delegated):
        return [pin(mesh, world, 1, "ready", 7, False), pin(mesh, world, 2, "delegate", 7, delegated)]

    def start(mesh, world, branch, stage, cut, **extra):
        return mesh.invoke(world, {"op": "start-environment-query", "source": source(), "branch": branch,
                                   "query": "review-request", "argument": 7, "stage": stage, "cut": cut, **extra})

    def renew(mesh, world, last, cut, **extra):
        return mesh.invoke(world, {"op": "renew-environment-query", "branch": last["ticket"]["branch"],
                                   "ticket": last["ticket"], "cut": cut, **extra})

    with Mesh({west: members[west]}) as mesh:
        fold = start(mesh, west, 1, 3, controls(mesh, west, 31))
        assert fold["frontier"] == "unfold" and fold["pending"][-1] == ["review", 31]
        sealed = mesh.invoke(west, {"op": "seal-environment-query", "branch": 1,
                                    "ticket": fold["ticket"], "root": 8})

    with Mesh({east: members[east]}) as mesh:
        cut = controls(mesh, east, 31)
        held = start(mesh, east, 1, 4, cut, archive=sealed["archive"])
        assert held["status"] == "pending" and held["frontier"] == "read"
        assert held["pending"][-1] == ["ready", 31]
        assert [2, "dispatch", 7, 2] in held["reused"]
        cut.append(pin(mesh, east, 3, "ready", 31, True))

    with Mesh({east: members[east]}) as mesh:
        restored = mesh.invoke(east, {"op": "inspect-environment-query", "branch": 1})
        assert restored["ticket"] == held["ticket"]
        approval = renew(mesh, east, restored, cut)
        op, evidence = approval["pending"][-1]
        assert op == "approve"
        checked = mesh.invoke(east, {"op": "resolve-environment-query", "branch": 1,
                                     "ticket": approval["ticket"], "reference": evidence})
        cut.append(pin(mesh, east, 4, "approve", evidence, True))
        accepted = renew(mesh, east, approval, cut)
        assert accepted["value"] == [checked["conclusion"], True]
        deeper = renew(mesh, east, accepted, cut, stage=7)
        assert deeper["value"] == accepted["value"] and deeper["proof"] == accepted["proof"]
        certificate = mesh.invoke(east, {"op": "certificate-environment-query", "branch": 1,
                                         "ticket": deeper["ticket"]})
        try:
            start(mesh, east, 2, 3, cut, archive=certificate)
        except ValueError:
            pass
        else:
            raise AssertionError("the offered proof exceeded the receiving branch's allowed unfolding")
        # Import only the rank-erased certificate. The branch still needs the live approval.
        withheld = start(mesh, east, 2, 4, cut[:-1], archive=certificate)
        assert withheld["pending"][-1] == ["approve", evidence]
        admitted = renew(mesh, east, withheld, cut)
        assert admitted["proof"] == accepted["proof"] and admitted["value"] == accepted["value"]
        switched = [pin(mesh, east, 5, "ready", 7, False), pin(mesh, east, 6, "delegate", 7, 31),
                    *cut[2:]]
        rewire = renew(mesh, east, admitted, switched)
        assert rewire["pending"][-1][0] == "approve" and rewire["pending"][-1][1] != evidence
        try:
            renew(mesh, east, withheld, cut)
        except ValueError as error:
            assert "stale or foreign" in str(error)
        else:
            raise AssertionError("a stale ticket changed a renewed proof branch")
    return {"origin": west, "receiver": east, "first_frontier": fold["pending"],
            "after_growing_stage": held["pending"], "accepted_statement": f"{checked['conclusion']:064x}",
            "approved_proof": f"{evidence:064x}", "same_proof_at_depths": [accepted["stage"], deeper["stage"]],
            "after_republication": rewire["pending"][-1][0]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
