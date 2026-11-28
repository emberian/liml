"""Turn the least differing premise depth into code another receiver can reopen."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime.environment_fibers import FiberComparison, ProofFamily
from runtime.environment_queries import LeafAnswer, QueryNetwork
from runtime.language import NativeKernel
from runtime.proof_inspection import ProofProbe, shortest_probe
from runtime.recursive_environment import RecursiveEnvironment


def run():
    kernel = NativeKernel(native_worker())
    sig = ["Nat", "Nat"]
    right_branch = call("leaf", {"add": [var("x"), 1]}, "right", {"return": var("right")})
    root_body = call("deep", var("x"), "left", {
        "if": [{"eq": [var("left"), 73]}, right_branch, {"return": 73}]})
    deep_body = call("leaf", var("x"), "answer", {"return": var("answer")})

    def unary(imports, body):
        return {"inputs": {"x": "Nat"}, "result": "Nat",
                "operations": {name: sig for name in imports}, "body": body}

    env = RecursiveEnvironment(kernel, {"leaves": {"leaf": sig}, "programs": [
        ["deep", unary(["leaf"], deep_body)], ["root", unary(["deep", "leaf"], root_body)]]})

    def offer(issuer, deep_value=73, direct_value=73):
        def cut(op, arg):
            assert op == "leaf"
            return LeafAnswer(deep_value if arg == 7 else direct_value, (arg, issuer))
        image = env.start("root", 7, 2, cut)
        return image.root_citations, (image.certificate(), cut)

    (s, left), a = offer(0)
    (s2, right), b = offer(4)
    (s3, shorter), c = offer(0, deep_value=11)
    (other, different), d = offer(0, direct_value=51)
    assert s == s2 == s3 and s != other
    offers = {left: a, right: b, shorter: c, different: d}
    family = ProofFamily(env, {0: list(offers)}, offers, max_stage=2)
    read = FiberComparison(family.with_cases({}), family, "proof").carry({})
    chosen = shortest_probe(family, left, right)
    assert chosen == ProofProbe((1,), "origin", 1)
    assert shortest_probe(family, left, left) is None
    assert shortest_probe(family, left, shorter) == ProofProbe((), "edge", 1)
    assert shortest_probe(family, left, different) == ProofProbe((), "conclusion")

    def inspect(probe, ref):
        return QueryNetwork.from_source(kernel, probe.source()).start("inspect", ref, read)

    left_run, right_run = inspect(chosen, left), inspect(chosen, right)
    assert (left_run.value, right_run.value) == ((True, (True, 0)), (True, (True, 4)))
    # The first child also differs, but requires two premise hops.
    assert inspect(ProofProbe((0, 0), "origin", 1), right).value == (True, (True, 4))
    assert inspect(ProofProbe((), "conclusion"), left).value == (True, (True, s))
    assert inspect(ProofProbe((), "edge", 0), left).value == (True, (True, 0))
    assert inspect(ProofProbe((), "edge", 2), left).value == (True, (False, 0))
    assert inspect(ProofProbe((1,), "origin", 2), left).value == (True, (False, 0))
    assert inspect(ProofProbe((2,), "origin", 1), left).value == (False, (False, 0))
    assert inspect(chosen, s).pending[-1] == ("proof-premise", (s, 1))
    receiver = QueryNetwork.from_source(kernel, chosen.source())
    assert receiver.open(left_run.archive()).repair(read).value == left_run.value
    return {"path": chosen.path, "probe": chosen.terminal, "index": chosen.index,
            "observed": [left_run.value, right_run.value]}


if __name__ == "__main__":
    print(run())
