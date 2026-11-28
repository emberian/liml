"""A resident choosing proofs across growing statement and derivation fibers."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.environment_cut import VatQueryCut
from runtime.environment_fibers import FiberComparison, FiberReads, ProofFamily
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.recursive_environment import RecursiveEnvironment
from runtime.vat import Refused


N, B = "Nat", "Bool"
PAIR = ["Pair", N, N]


def observer(kernel):
    leaves = {**FiberReads.signatures, "choose-new": [N, N], "accept": [N, B]}
    ids = var("input")

    def decl(name, param, result, imports, body):
        return [name, {"inputs": {"input": param}, "result": result, "operations": imports, "body": body}]

    check = call("retain-proof", ids, "proof",
                 call("proof-reading", var("proof"), "reading",
                      call("accept", var("reading"), "ok", {"return": var("ok")})))

    def verify(proof):
        return call("check", {"pair": [ids, proof]}, "ok", {"return": var("ok")})

    discharge = call("carried-proof", ids, "prior",
                     {"if": [{"fst": var("prior")}, verify({"snd": var("prior")}),
                             call("choose-new", ids, "offered", verify(var("offered")))]})
    tail = call("all", {"add": [ids, 1]}, "rest", {"return": var("rest")})
    here = call("discharge", {"snd": var("case")}, "ok", {"if": [var("ok"), tail, {"return": False}]})
    fold = call("family-case", ids, "case", {"if": [{"fst": var("case")}, here, {"return": True}]})
    option = ["Pair", B, N]
    follow = call("first-origin-root", {"snd": var("child")}, "root", {"return": var("root")})
    origin = call("proof-origin", {"pair": [ids, 1]}, "slot", {"return": var("slot")})
    walk = call("proof-premise", {"pair": [ids, 0]}, "child", {"if": [{"fst": var("child")}, follow, origin]})
    report = call("proof-conclusion", ids, "statement",
                  call("first-origin-root", ids, "root", {"return": {"pair": [var("statement"), var("root")]}}))
    return RecursiveEnvironment(kernel, {"leaves": leaves, "programs": [
        decl("all", N, B, {"family-case": leaves["family-case"], "discharge": [N, B], "all": [N, B]}, fold),
        decl("discharge", N, B, {"carried-proof": leaves["carried-proof"],
                                 "choose-new": [N, N], "check": [PAIR, B]}, discharge),
        decl("check", PAIR, B, {k: leaves[k] for k in ("retain-proof", "proof-reading", "accept")}, check),
        decl("keep", PAIR, N, {"retain-proof": [PAIR, N]},
             call("retain-proof", ids, "same", {"return": var("same")})),
        decl("first-origin-root", N, option, {"first-origin-root": [N, option],
             **{k: leaves[k] for k in ("proof-origin", "proof-premise")}}, walk),
        decl("where-proved", N, ["Pair", N, option],
             {"proof-conclusion": leaves["proof-conclusion"], "first-origin-root": [N, option]}, report)]})


def run(directory):
    kernel = NativeKernel(native_worker())
    observations = RecursiveEnvironment(kernel, {"leaves": {"reading": [N, N]}, "programs": [
        ["reading-at", {"inputs": {"location": N}, "result": N, "operations": {"reading": [N, N]},
                        "body": call("reading", var("location"), "answer", {"return": var("answer")})}]]})
    client = observer(kernel)
    west, east = 17, 29
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (west, east)}
    with Mesh(members) as mesh:
        def publish(vat, root, argument, value):
            mesh.invoke(vat, {"op": "publish", "root": root, "entries": [[0, argument, int(value)]]})
            return vat, root, 0

        def offer(vat, root, value):
            pin = publish(vat, root, 7, value)
            receiving = VatQueryCut(observations, mesh, {("reading", 7): pin})
            image = observations.start("reading-at", 7, 1, receiving)
            return image.root_citations, (image.certificate(), receiving)

        (s, a), oa = offer(west, 1, 73)
        (same, b), ob = offer(east, 1, 73)
        (different, c), oc = offer(west, 2, 81)
        assert same == s and a != b and different != s
        # One receiver-mapped immutable cut per archived derivation. Even a
        # same-valued live supplier cannot reauthorize another supplier's proof.
        try:
            ProofFamily(observations, {10: [a]}, {a: (oa[0], ob[1])}, max_stage=1)
        except Refused:
            pass
        else:
            raise AssertionError("the alternative publication replaced the pinned proof")
        old = ProofFamily(observations, {10: [a, b]}, {a: oa, b: ob}, max_stage=1)
        grown = ProofFamily(observations, {10: [a, b], 20: [b], 30: [c], 40: [a]},
                            {a: oa, b: ob, c: oc}, max_stage=1)
        empty = ProofFamily(observations, {}, {}, max_stage=1)
        assert old.resolve(a)["conclusion"] == old.resolve(b)["conclusion"] == s
        pins = {("accept", ref): publish(east, 10 + i, ref, True)
                for i, ref in enumerate([s, different, a, b, c])}
        pins["choose-new", 10] = publish(east, 16, 10, a)

        def reads(family, policies):
            cut = VatQueryCut(client, mesh, policies)
            return lambda op, arg: family(op, arg) if op in FiberReads.signatures else cut(op, arg)

        initial = FiberComparison(empty, old, "proof").carry({})
        old_run = client.start("all", 0, 4, reads(initial, pins))
        assert old_run.value is True
        selected = {arg[0]: proof for name, arg, proof, _ in old_run.primitive_evidence()
                    if name == "retain-proof"}
        assert selected == {10: a}
        by_statement, by_proof = (FiberComparison(old, grown, mode) for mode in ("statement", "proof"))
        assert by_statement.uncovered == (30,) and by_proof.uncovered == (20, 30, 40)
        counter = by_proof.separator(20)
        assert all(counter & options for options in by_proof.before.values())
        assert not counter & by_proof.after[20]
        what, why = by_statement.carry(selected), by_proof.carry(selected)
        assert what.missing == (30,) and why.missing == (20, 30)
        # Case 40 can use the actual selected proof even though another possible
        # old predicate (accepting only b) could not have been transferred to 40.
        assert why.inherited[40] == (10, a, a)
        # Under the statement projection the new case uses b to realize the
        # same reading as a. The two concrete proof references remain visible.
        assert what.inherited[20] == (10, a, b)

        statement_run = client.start("all", 0, 8, reads(what, pins))
        proof_run = client.start("all", 0, 8, reads(why, pins))
        assert statement_run.pending[-1] == ("choose-new", 30)
        assert proof_run.pending[-1] == ("choose-new", 20)
        pins["choose-new", 20] = publish(east, 17, 20, b)
        pins["choose-new", 30] = publish(east, 18, 30, c)
        fulfilled = [im.repair(reads(adapter, pins)) for im, adapter in
                     ((statement_run, what), (proof_run, why))]
        assert all(im.value is True for im in fulfilled)
        requests = [[arg for name, arg, _, _ in im.primitive_evidence() if name == "choose-new"]
                    for im in fulfilled]
        assert requests == [[30], [20, 30]]

        # The recipient retests the actual predicate in its environment. A
        # carried proof may still be a member when the resident now rejects it.
        denied = dict(pins)
        denied["accept", s] = publish(east, 19, s, False)
        assert fulfilled[0].repair(reads(what, denied)).value is False

        chosen = client.start("keep", (10, a), 1, reads(what, pins))
        assert chosen.value == a
        revoked = ProofFamily(observations, {10: [b]}, {b: ob}, max_stage=1)
        narrowed = FiberComparison(old, revoked, "statement").carry(selected)
        suspended = chosen.repair(reads(narrowed, pins))
        assert suspended.pending[-1] == ("retain-proof", (10, a))
        alternative = client.start("keep", (10, b), 1, reads(narrowed, pins))
        assert alternative.value == b and narrowed.inherited[10] == (10, a, b)
    return {"uniform_obstructions": {"statement": by_statement.uncovered, "proof": by_proof.uncovered},
            "actual_witness_requests": {"statement": requests[0], "proof": requests[1]},
            "revoked": suspended.pending[-1][0], "same_statement_alternative": alternative.value == b}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
