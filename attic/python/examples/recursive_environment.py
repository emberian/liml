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
    observations = {"ready": ["Nat", "Bool"], "delegate": nn}
    leaves = {**observations, "admit": ["Nat", "Bool"]}
    # Both citations look forward. The proof import also recurs through handover.
    programs = [["next-proof", {"cite": "handover", "observe": "proof"}],
                ["next-statement", {"cite": "handover", "observe": "statement"}]]
    for name, other in (("dispatch", "review"), ("review", "dispatch")):
        # Encountering a ready desk ends the recursion at its current address.
        descend = call("delegate", var("desk"), "next",
                       call(other, var("next"), "result", {"return": var("result")}))
        expr = call("ready", var("desk"), "open",
                    {"if": [var("open"), {"return": var("desk")}, descend]})
        programs.append([name, {"inputs": {"desk": "Nat"}, "result": "Nat",
                                "operations": {other: nn, **observations}, "body": expr}])
    claim_type = ["Pair", "Nat", "Nat"]
    transfer = call("delegate", var("desk"), "next",
                    call("next-proof", var("next"), "claim",
                         call("admit", {"snd": var("claim")}, "allow",
                              {"if": [var("allow"), {"return": {"fst": var("claim")}},
                                      {"return": 0}]})))
    handover = call("ready", var("desk"), "open",
                    {"if": [var("open"), {"return": var("desk")}, transfer]})
    programs.append(["handover", {"inputs": {"desk": "Nat"}, "result": "Nat",
                                  "operations": {"next-proof": ["Nat", claim_type], **leaves},
                                  "body": handover}])
    statement = call("next-statement", var("desk"), "claim",
                     call("admit", {"snd": var("claim")}, "allow", {"return": var("allow")}))
    programs.append(["allow-statement", {"inputs": {"desk": "Nat"}, "result": "Bool",
                                         "operations": {"next-statement": ["Nat", claim_type],
                                                        "admit": leaves["admit"]},
                                         "body": statement}])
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

        # A recursive body can *compute with* the canonical proof of its recursive
        # result. Bind policy rows at two desks to precisely those completed proofs.
        def current():
            return VatQueryCut(receiver, mesh, pins)

        tail = receiver.start("handover", 11, 1, current())
        tail_statement, tail_proof = tail.root_citations
        publish(east, 101, "admit", tail_proof, True)
        publish(east, 102, "admit", tail_statement, True)
        middle = receiver.start("handover", 31, 3, current())
        assert middle.value == 11
        publish(east, 103, "admit", middle.root_citations[1], True)
        chain = receiver.start("handover", 7, 5, current())
        high = chain.deepen(8, current())
        assert chain.value == high.value == 11
        assert chain.certificate() == high.certificate() and chain.root_citations == high.root_citations
        assert list(chain.primitive_evidence())[-2:] == [
            ("admit", tail_proof, True, (east, 101, 0)),
            ("admit", middle.root_citations[1], True, (east, 103, 0))]
        assert receiver.open_certificate(chain.certificate(), max_stage=5).stage == 5
        try:
            receiver.open_certificate(chain.certificate(), max_stage=4)
        except Refused:
            pass
        else:
            raise AssertionError("unranked admission exceeded the receiver's chosen stage")
        by_statement = receiver.start("allow-statement", 11, 3, current())
        assert by_statement.value is True

        # Republish the same value at the same desk with another actual proof
        # origin. The previous statement policy still succeeds. The proof-reading
        # resident now asks the receiver about that new proof and branches on it.
        publish(west, 5, "ready", 11, True)
        replacement = tail.repair(current())
        new_statement, new_proof = replacement.root_citations
        assert new_statement == tail_statement and new_proof != tail_proof
        assert by_statement.repair(current()).value is True
        unpaid = high.repair(current())
        assert unpaid.frontier.kind == "read" and unpaid.pending[-1] == ("admit", new_proof)
        assert unpaid.root_citations == (None, None)
        assert unpaid.resolve(new_proof)["conclusion"] == new_statement
        publish(east, 104, "admit", new_proof, False)
        denied = middle.repair(current())
        assert denied.value == 0
        publish(east, 105, "admit", denied.root_citations[1], True)
        redirected = unpaid.repair(current())
        assert redirected.value == 0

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
            "recursive_policy_at_stages_5_and_8": [chain.value, high.value],
            "same_statement_new_proof_policy": redirected.value,
            "primitive_evidence": facts, "rerouted_evidence": list(changed.primitive_evidence())}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
