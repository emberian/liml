"""A resident asks another vat about the particular proof of an unchanged statement."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.environment_queries import source
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.environment_cut import VatQueryCut
from runtime.environment_queries import QueryNetwork
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram, encode_value


def review_source():
    code = source()
    code["leaves"]["reviewed"] = ["Nat", "Bool"]
    code["programs"].extend([
        ["what", {"cite": "item", "observe": "statement"}],
        ["why", {"cite": "item", "observe": "proof"}],
    ])
    citation = ["Pair", "Nat", "Nat"]
    reviewer = OperationProgram.compile({"order": "Nat"}, {
        "what": ["Nat", citation], "why": ["Nat", citation], "reviewed": ["Nat", "Bool"]},
        ["Pair", "Nat", "Bool"],
        call("what", var("order"), "claim",
             call("why", var("order"), "reason",
                  call("reviewed", {"snd": var("reason")}, "ok",
                       {"return": {"pair": [{"snd": var("claim")}, var("ok")]}}))))
    code["programs"].append(["review", reviewer.source()])
    return code


def run(directory):
    kernel = NativeKernel(native_worker())
    checked = QueryNetwork.from_source(kernel, review_source())
    west, east = 17, 29
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (west, east)}
    with Mesh(members) as mesh:
        def admit(pins, name, arg, value, world, root):
            tin, tout = checked.signatures[name]
            mesh.invoke(world, {"op": "publish", "root": root,
                                "entries": [[0, encode_value(tin, arg), encode_value(tout, value)]]})
            pins[name, arg] = world, root, 0

        past, current = {}, {}
        admit(past, "depot", 1, 10, west, 1)
        admit(past, "manifest", 10, (7, 301), west, 2)
        prior = checked.start("review", 1, VatQueryCut(checked, mesh, past))
        old_reference = prior.pending[-1][1]
        admit(past, "reviewed", old_reference, True, west, 3)
        accepted = prior.repair(VatQueryCut(checked, mesh, past))
        old_claim = accepted.resolve(old_reference)["conclusion"]
        assert accepted.value == (old_claim, True)
        archive = json_words.loads(json_words.dumps(accepted.archive()))
        admit(current, "depot", 1, 20, east, 1)
        admit(current, "manifest", 20, (7, 302), east, 2)

    receiver = QueryNetwork.from_source(kernel, review_source())
    with Mesh({east: members[east]}) as mesh:
        pending = receiver.open(archive).repair(VatQueryCut(receiver, mesh, current))
        assert pending.pending[:-1] == (("review", 1),)
        service, new_reference = pending.pending[-1]
        assert service == "reviewed" and new_reference != old_reference
        assert pending.reused["review", 1] == 1
        old_proof, new_proof = accepted.resolve(old_reference), pending.resolve(new_reference)
        assert old_proof["premises"] != new_proof["premises"]
        assert old_proof["conclusion"] == new_proof["conclusion"] == old_claim
        assert pending.resolve(old_claim)["value"] == 7
        assert pending.resolve(new_proof["premises"][0])["kind"] == "query-derivation/1"
        mesh.invoke(east, {"op": "publish", "root": 3, "entries": [[0, new_reference, 0]]})
        current["reviewed", new_reference] = east, 3, 0
        final = pending.repair(VatQueryCut(receiver, mesh, current))
        assert final.value == (old_claim, False)
    return {"judgment": pending.resolve(old_claim), "old_proof": f"{old_reference:064x}",
            "new_proof": f"{new_reference:064x}", "retained_inputs": pending.reused["review", 1],
            "old_review": accepted.value[1], "current_review": final.value[1]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
