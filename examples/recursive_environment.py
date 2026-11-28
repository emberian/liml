"""Reopen a recursively delegated read, deepen its frontier, and admit its missing grant."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.environment_cut import VatQueryCut
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.recursive_environment import Frontier, RecursiveEnvironment
from runtime.vat import Refused


def source():
    nn = ["Nat", "Nat"]
    leaves = {"ready": ["Nat", "Bool"], "delegate": nn}
    programs = []
    for name, other in (("dispatch", "review"), ("review", "dispatch")):
        # Encountering a ready desk ends the recursion at its current address.
        descend = call("delegate", var("desk"), "next",
                       call(other, var("next"), "result", {"return": var("result")}))
        expr = call("ready", var("desk"), "open",
                    {"if": [var("open"), {"return": var("desk")}, descend]})
        programs.append([name, {"inputs": {"desk": "Nat"}, "result": "Nat",
                                "operations": {other: nn, **leaves}, "body": expr}])
    # A forwarding cycle without a primitive or base case.
    programs.append(["loop", {"inputs": {"desk": "Nat"}, "result": "Nat",
                              "operations": {"loop": nn},
                              "body": call("loop", var("desk"), "again", {"return": var("again")})}])
    return {"leaves": leaves, "programs": programs}


def run(directory):
    environment = RecursiveEnvironment(NativeKernel(native_worker()), source())
    west, east = 17, 29
    desks = [7, 31, 11]
    members = {vat: local_member(vat, directory / f"{vat}.sqlite") for vat in (west, east)}
    with Mesh(members) as mesh:
        pins = {}

        def publish(vat, root, name, desk, answer):
            mesh.invoke(vat, {"op": "publish", "root": root,
                              "entries": [[0, desk, int(answer)]]})
            pins[name, desk] = (vat, root, 0)

        publish(west, 1, "ready", desks[0], False)
        publish(west, 2, "delegate", desks[0], desks[1])
        publish(east, 1, "ready", desks[1], False)
        publish(east, 2, "delegate", desks[1], desks[2])
        incomplete = VatQueryCut(environment, mesh, pins)
        publish(west, 3, "ready", desks[2], True)
        complete = VatQueryCut(environment, mesh, pins)

        start = environment.start("dispatch", desks[0], 2, complete)
        prefix = (("dispatch", desks[0]), ("review", desks[1]), ("dispatch", desks[2]))
        assert start.frontier == Frontier("unfold", prefix)
        assert ("ready", desks[2]) not in complete.reads
        # A new installation checks every archived edge before it reuses any native cursor.
        receiver = RecursiveEnvironment(NativeKernel(native_worker()), source())
        transferred = receiver.open(json_words.loads(json_words.dumps(start.archive())))
        waiting = transferred.deepen(3, incomplete)
        assert waiting.frontier == Frontier("read", (*prefix, ("ready", desks[2])))
        assert waiting.reused_replies == 4
        # The exact native state after the earlier delegate reply survives deepening.
        assert waiting.cursors(0, "dispatch", 7)[2] is transferred.cursors(0, "dispatch", 7)[2]
        done = waiting.repair(complete)
        later = done.deepen(6, complete)
        assert done.value == later.value == desks[2] and done.frontier is None
        assert done.certificate() == later.certificate()
        assert receiver.start("dispatch", desks[0], 6, complete).certificate() == done.certificate()
        # A receiver can also admit the rank-erased derivation alone. Its longest
        # chain of resident invocations determines the least sufficient stage.
        opened = receiver.open_certificate(json_words.loads(json_words.dumps(later.certificate())))
        assert opened.stage == 3 and opened.certificate() == done.certificate()
        assert opened.repair(incomplete).frontier == waiting.frontier
        facts = list(done.primitive_evidence())
        assert facts == [("ready", 7, False, (west, 1, 0)), ("delegate", 7, 31, (west, 2, 0)),
                         ("ready", 31, False, (east, 1, 0)), ("delegate", 31, 11, (east, 2, 0)),
                         ("ready", 11, True, (west, 3, 0))]

        # The receiving cut can change even after success. A new first delegate
        # skips desk 31; the old derivation no longer supplies an active premise.
        publish(west, 4, "delegate", desks[0], desks[2])
        changed = later.repair(VatQueryCut(receiver, mesh, pins))
        assert changed.value == later.value and changed.certificate() != later.certificate()
        assert [fact[:2] for fact in changed.primitive_evidence()] == [
            ("ready", 7), ("delegate", 7), ("ready", 11)]

    reads = []

    def grants_everything(name, argument):
        reads.append((name, argument))
        return 999

    for bound in (0, 1, 8):
        parked = receiver.start("loop", 5, bound, grants_everything)
        assert parked.frontier == Frontier("unfold", (("loop", 5),) * (bound + 1))
    assert not reads
    # Even a type-correct, internally consistent forged stage-zero leaf is refused.
    forged = receiver.start("loop", 5, 0, grants_everything).archive()
    forged["nodes"][0]["value"] = 999
    try:
        receiver.open(forged)
    except Refused:
        pass
    else:
        raise AssertionError("a receiving archive supplied the unfolding boundary")
    return {"unfolding_frontier": start.frontier.stack, "missing_publication": waiting.frontier.stack,
            "prefix_replies_reused": waiting.reused_replies, "value": done.value,
            "primitive_evidence": facts, "rerouted_evidence": list(changed.primitive_evidence())}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
