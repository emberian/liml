"""Rehydrate a desk when its manifest moves and a new registry check is withheld."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from runtime import json_words
from runtime.environment_cut import VatQueryCut
from runtime.environment_queries import QueryNetwork
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram, encode_value

N = "Nat"
STAMP = ["Pair", N, N]
BOOL = "Bool"
DISPLAY = ["Pair", N, BOOL]


def source():
    leaves = {"depot": [N, N], "manifest": [N, STAMP], "price": [N, N], "permit": [N, BOOL]}
    programs = []

    def body(name, imports, result, expr):
        code = OperationProgram.compile({"order": N}, imports, result, expr)
        programs.append([name, code.source()])

    def call(alias, arg, bind, then):
        return {"perform": {"op": alias, "arg": arg, "bind": bind, "then": then}}

    def v(name):
        return {"param": name}

    def ret(x):
        return {"return": x}

    body("shipment", {"depot": [N, N], "manifest": [N, STAMP]}, STAMP,
         call("depot", v("order"), "where", call("manifest", v("where"), "claim", ret(v("claim")))))
    body("item", {"shipment": [N, STAMP]}, N,
         call("shipment", v("order"), "claim", ret({"fst": v("claim")})))
    body("quote", {"item": [N, N], "price": [N, N]}, N,
         call("item", v("order"), "sku", call("price", v("sku"), "amount", ret(v("amount")))))
    body("audit", {"shipment": [N, STAMP], "permit": [N, BOOL]}, BOOL,
         call("shipment", v("order"), "claim",
              call("permit", {"snd": v("claim")}, "allowed", ret(v("allowed")))))
    body("desk", {"quote": [N, N], "audit": [N, BOOL]}, DISPLAY,
         call("quote", v("order"), "cost",
              call("audit", v("order"), "admitted", ret({"pair": [v("cost"), v("admitted")]}))))
    return dict(leaves=leaves, programs=programs)


def run(directory):
    west, east = 17, 29
    members = {world: local_member(world, directory / f"{world}.sqlite") for world in (west, east)}
    kernel = NativeKernel(native_worker())
    graph = QueryNetwork.from_source(kernel, source())

    def publish(mesh, world, root, name, arg, value):
        t, u = graph.signatures[name]
        mesh.invoke(world, {"op": "publish", "root": root,
                            "entries": [[0, encode_value(t, arg), encode_value(u, value)]]})
        return (world, root, 0)

    order, item = 1, 7
    with Mesh(members) as mesh:
        old = {("depot", order): publish(mesh, west, 1, "depot", order, 10),
               ("manifest", 10): publish(mesh, west, 2, "manifest", 10, (item, 301)),
               ("permit", 301): publish(mesh, west, 3, "permit", 301, True),
               ("price", item): publish(mesh, east, 1, "price", item, 42)}
        first = graph.start("desk", order, VatQueryCut(graph, mesh, old))
        assert first.value == (42, True)
        archive = json_words.loads(json_words.dumps(first.archive()))
        current = {("depot", order): publish(mesh, east, 2, "depot", order, 20),
                   ("manifest", 20): publish(mesh, east, 3, "manifest", 20, (item, 302)),
                   ("price", item): old[("price", item)]}
        permit = publish(mesh, east, 4, "permit", 302, False)

    # The receiving installation chooses the admitted source. Validate the old
    # conditional derivation even though the originating depot is now offline.
    receiving = QueryNetwork.from_source(kernel, source())
    saved = receiving.open(archive)
    with Mesh({east: members[east]}) as mesh:
        cut = VatQueryCut(receiving, mesh, current)
        held = saved.repair(cut)
        assert held.pending == (("desk", order), ("audit", order), ("permit", 302))
        assert held.reused[("quote", order)] == 2 and held.reused[("audit", order)] == 0
        assert cut.reads == [("depot", order), ("manifest", 20), ("price", item), ("permit", 302)]
        assert ("manifest", 10) not in held.nodes and ("permit", 301) not in held.nodes
        # An unreached branch and a withheld primitive carry no current authority.
        landed = receiving.open(json_words.loads(json_words.dumps(held.archive())))
        paid = dict(current)
        paid[("permit", 302)] = permit
        end = landed.repair(VatQueryCut(receiving, mesh, paid))
        fresh = receiving.start("desk", order, VatQueryCut(receiving, mesh, paid))
        assert end.value == (42, False) and end.archive() == fresh.archive()
    return {"old": first.value, "current_leaf_reads": cut.reads, "parked": held.pending,
            "reused_quote_replies": held.reused[("quote", order)],
            "reused_audit_replies": held.reused[("audit", order)], "new": end.value}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
