"""Carry a query to a growing witness fiber and inspect its receiver-checked Candle proof."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle import common, transport
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram


def source():
    cited = ["Pair", "Nat", "Nat"]
    reviewer = OperationProgram.compile(
        {"order": "Nat"}, {"what": ["Nat", cited], "why": ["Nat", cited]}, cited,
        call("what", var("order"), "claim",
             call("why", var("order"), "reason",
                  {"return": {"pair": [{"snd": var("claim")}, {"snd": var("reason")}]}})))
    return {"leaves": {"clearance": ["Nat", "Nat"], "unused": ["Nat", "Nat"]},
            "programs": [["what", {"cite": "clearance", "observe": "statement"}],
                         ["why", {"cite": "clearance", "observe": "proof"}],
                         ["review", reviewer.source()]]}


def run(directory):
    west, east = 17, 29
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (west, east)}
    old = {"scope": [west, 1], "cases": [[41, [7, 9]]]}
    delta = {"scope": [east, 2], "cases": [[53, [9, 7]]]}
    grown = {"scope": [east, 3], "cases": old["cases"] + delta["cases"]}
    witness = 7
    old_proof = common.prove(**old, witness=witness)
    delta_proof = common.prove(**delta, witness=witness)
    transported = transport.compose(grown, witness, [{"claim": old, "proof": old_proof},
                                                       {"claim": delta, "proof": delta_proof}])

    def publish(mesh, world, root, claim, proof):
        mesh.invoke(world, {"op": "publish-environment-witness", "root": root,
                            "claim": claim, "witness": witness, "certificate": proof})

    def pin(root, claim, name="clearance"):
        return {"query": name, "argument": 1, "root": root, "claim": claim}

    def start(mesh, world, cut, **extra):
        return mesh.invoke(world, {"op": "start-environment-query", "branch": 1, "source": source(),
                                   "query": "review", "argument": 1, "cut": cut, **extra})

    def resolve(mesh, world, head, ref):
        return mesh.invoke(world, {"op": "resolve-environment-query", "branch": 1,
                                   "ticket": head["ticket"], "reference": ref})

    with Mesh({west: members[west]}) as mesh:
        publish(mesh, west, 14, old, old_proof)
        previous = start(mesh, west, [pin(14, old)])
        statement, proof = previous["value"]
        prior = resolve(mesh, west, previous, proof)
        assert prior["conclusion"] == statement
        assert prior["origin"] == [west, 14, 1, int(old_proof["event_sha256"], 16)]
        archive = mesh.invoke(west, {"op": "seal-environment-query", "branch": 1,
                                     "ticket": previous["ticket"], "root": 15})["archive"]

    with Mesh({east: members[east]}) as mesh:
        publish(mesh, east, 8, old, old_proof)
        publish(mesh, east, 9, grown, transported)
        bad = dict(transported, event_sha256="0" * 64)
        publish(mesh, east, 10, grown, bad)
        for wrong in (8, 10):
            try:
                start(mesh, east, [pin(wrong, grown)], archive=archive)
            except ValueError as error:
                expected = "receiving query interpretation" if wrong == 8 else "transport"
                assert expected in str(error), error
            else:
                raise AssertionError("the receiving vat admitted a mismatched Candle judgment")

        current = start(mesh, east, [pin(9, grown), pin(10, grown, "unused")], archive=archive)
        shared_statement, changed_proof = current["value"]
        assert current["reads"] == [["clearance", 1]] and ["review", 1, 1] in current["reused"]
        assert shared_statement == statement and changed_proof != proof
        assert resolve(mesh, east, current, statement)["value"] == witness
        checked = resolve(mesh, east, current, changed_proof)
        assert checked["origin"] == [east, 9, 1, int(transported["event_sha256"], 16)]
        assert checked["conclusion"] == shared_statement
        held = mesh.invoke(east, {"op": "renew-environment-query", "branch": 1,
                                  "ticket": current["ticket"], "cut": []})
        assert held["pending"] == [["review", 1], ["what", 1], ["clearance", 1]]
    return {"common_witness": witness, "retained_statement": f"{statement:064x}",
            "old_candle_event": old_proof["event_sha256"],
            "grown_candle_event": transported["event_sha256"],
            "old_query_proof": f"{proof:064x}", "grown_query_proof": f"{changed_proof:064x}",
            "verified_reads": current["reads"], "withheld": held["pending"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
