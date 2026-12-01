"""Reopen two derivations of one judgment through durable proof-family methods."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.environment_proof_fiber import observer
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.environment_fibers import FiberReads
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member


def run(directory):
    world = 17
    members = {world: local_member(world, directory / "receiver.sqlite")}
    caller = observer(NativeKernel(native_worker())).source()
    offers_source = {"leaves": {"reading": ["Nat", "Nat"]}, "programs": [
        ["value", {"inputs": {"port": "Nat"}, "result": "Nat", "operations": {"reading": ["Nat", "Nat"]},
                   "body": call("reading", var("port"), "answer", {"return": var("answer")})}]]}

    def invoke(mesh, operation, **args):
        return mesh.invoke(world, dict(op=operation, **args))

    def pin(mesh, name, argument, value, root):
        invoke(mesh, "publish", root=root, entries=[[0, argument, int(value)]])
        return [name, argument, root, 0]

    def begin(mesh, branch, source, query, argument, cut, stage):
        return invoke(mesh, "start-environment-query", branch=branch, source=source, query=query,
                      argument=argument, cut=cut, stage=stage)

    def seal(mesh, result, root):
        return invoke(mesh, "seal-environment-query", branch=result["ticket"]["branch"],
                      ticket=result["ticket"], root=root)

    def renew(mesh, result, cut):
        return invoke(mesh, "renew-environment-query", branch=result["ticket"]["branch"],
                      ticket=result["ticket"], cut=cut)

    def bindings(root):
        return [{"query": name, "family": {"publication": root, "method": name}} for name in FiberReads.signatures]

    def reject(mesh, op, message, **args):
        try:
            invoke(mesh, op, **args)
        except ValueError as err:
            assert message in str(err), str(err)
        else:
            raise AssertionError("expected refusal: " + message)

    with Mesh(members) as mesh:
        offers, statements = [], []
        for i, value in enumerate([23, 23, 45]):
            cut = [pin(mesh, "reading", 7, value, 10 + i)]
            read = begin(mesh, 101 + i, offers_source, "value", 7, cut, 1)
            root = 20 + i
            seal(mesh, read, root)
            offers.append({"proof": read["proof"], "seal": root, "cut": cut})
            statements.append(read["statement"])
        a, b, c = (o["proof"] for o in offers)
        s, same, other = statements
        assert s == same and a != b and other != s
        before = [[10, [a, b]]]
        seed = dict(source=offers_source, max_stage=1, before=[], after=before,
                    offers=offers[:2], observe="proof", selection={"chosen": []})
        added = invoke(mesh, "publish-family-environment-query", root=30, **seed)
        assert added["selection"] == "owner" and added["missing"] == [10]
        # An alternative interpretation with equal values cannot validate the
        # selected offer whose publication identity differs.
        bad_offers = [dict(offers[0], cut=offers[1]["cut"]), offers[1]]
        reject(mesh, "publish-family-environment-query", "particular derivation",
               root=90, **dict(seed, offers=bad_offers))
        old_cut = bindings(30) + [pin(mesh, "choose-new", 10, a, 40), pin(mesh, "accept", a, True, 41)]
        old = begin(mesh, 200, caller, "all", 0, old_cut, 4)
        assert old["value"] is True
        seal(mesh, old, 31)
        chosen = {"seal": 31, "cut": old_cut, "query": "retain-proof", "max_stage": 4}
        current = dict(source=offers_source, max_stage=1, before=before,
                       after=[[10, [a, b]], [20, [b]], [30, [c]], [40, [a]]],
                       offers=offers, selection=chosen)
        stmt = invoke(mesh, "publish-family-environment-query", root=32, **current, observe="statement")
        why = invoke(mesh, "publish-family-environment-query", root=33, **current, observe="proof")
        assert stmt["selection"] == why["selection"] == "sealed"
        assert stmt["missing"] == [30] and why["missing"] == [20, 30]
        assert why["uncovered"] == [20, 30, 40]
        reject(mesh, "publish-family-environment-query", "cut of the sealed consumer",
               root=91, **dict(current, selection=dict(chosen, cut=old_cut[:-1])), observe="proof")
        # A family may consume local tables and Candle witnesses; its proof
        # suppliers do not recursively acquire another whole family.
        nested = [dict(offers[0], cut=bindings(30)), *offers[1:]]
        reject(mesh, "publish-family-environment-query", "expected fields",
               root=92, **dict(current, offers=nested), observe="proof")
        approval = [pin(mesh, "accept", ref, True, 50 + i) for i, ref in enumerate([s, other, a, b, c])]
        receipts = [begin(mesh, 201 + i, caller, "all", 0, bindings(root) + approval, 8)
                    for i, root in enumerate([32, 33])]
        assert [r["pending"][-1] for r in receipts] == [["choose-new", 30], ["choose-new", 20]]

    with Mesh(members) as mesh:
        restored = [invoke(mesh, "inspect-environment-query", branch=b) for b in [201, 202]]
        assert [r["ticket"] for r in restored] == [r["ticket"] for r in receipts]
        supplies = [pin(mesh, "choose-new", 20, b, 60), pin(mesh, "choose-new", 30, c, 61)]
        finished = [renew(mesh, result, bindings(root) + approval + supplies)
                    for result, root in zip(restored, [32, 33])]
        asks = [[arg for op, arg in result["reads"] if op == "choose-new"] for result in finished]
        assert asks == [[30], [20, 30]] and all(result["value"] is True for result in finished)
        kept = begin(mesh, 203, caller, "keep", [10, a], bindings(32), 1)
        assert kept["value"] == a
        shrink = dict(current, after=[[10, [b]]], offers=offers[:2])
        invoke(mesh, "publish-family-environment-query", root=34, **shrink, observe="statement")
        removed = renew(mesh, kept, bindings(34))
        assert removed["pending"][-1] == ["retain-proof", [10, a]]
        other_proof = begin(mesh, 204, caller, "keep", [10, b], bindings(34), 1)
        assert other_proof["value"] == b
        withdrawn = renew(mesh, other_proof, [])
        assert withdrawn["pending"][-1] == ["retain-proof", [10, b]]
        packet_a = begin(mesh, 205, caller, "where-proved", a, bindings(32), 3)
        packet_b = begin(mesh, 206, caller, "where-proved", b, bindings(32), 3)
        assert packet_a["value"] == [s, [True, 10]] and packet_b["value"] == [s, [True, 11]]
        # A known closed leaf ends the premise walk. An absent parent or a
        # withdrawn read method must suspend instead of signifying end-of-list.
        assert renew(mesh, packet_a, bindings(34))["pending"][-1] == ["proof-conclusion", a]
        limited = [r for r in bindings(34) if r["query"] != "proof-origin"]
        blocked = renew(mesh, packet_b, limited)
        assert blocked["pending"][-1][0] == "proof-origin"
    return {"historical_selection": why["selection"], "asks_after_restart": asks,
            "retracted_selected_proof": removed["pending"][-1][0],
            "source_read_publication_roots": [packet_a["value"][1][1], packet_b["value"][1][1]],
            "withdrawn_binding": withdrawn["pending"][-1][0]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
