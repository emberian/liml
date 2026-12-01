"""Two screenshots pay separate cases, then a resident clock identifies them."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus import section_client as ui
from examples import presented_clock_port as clocks
from examples.scoped_itinerary import DONOR, MID, members
from examples.scoped_operation import var
from runtime import clock_port, clock_section, json_words
from runtime.mesh import Mesh
from runtime.operation_program import encode_value


def exercise(directory):
    desks = members(directory)
    def rpc(mesh, op, **kw):
        return mesh.invoke(MID, {"op": op, **kw})
    def publish(mesh, root, port, buys=(), imports=(), mode="strict", visible=True):
        return rpc(mesh, "publish-clock-section", root=root, port=port, spends=list(buys), imports=list(imports),
                   frustum={"mode": mode, "resident": {"return": visible}})
    def pins(section):
        return [{"query": k, "clock_section": {"world": MID, "root": section["root"], "component": k}}
                for k in ("status", "evidence", "origin", "step")]
    def table(mesh, name, arg, answer, root):
        src, dst = ui.LEAVES[name]
        rpc(mesh, "publish", root=root, entries=[[0, encode_value(src, arg), encode_value(dst, answer)]])
        return [name, arg, root, 0]
    def clause(item, rep):
        return next(c for c in item["classes"] if c["representative"] == rep)

    port_root = 303
    p = var("position")
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        mixed = rpc(mesh, "root-info", root=port_root)
        original = rpc(mesh, "inspect-environment-query", branch=303)
        first = rpc(mesh, "seal-environment-query", branch=303, root=602, ticket=original["ticket"])
        address, claim = clock_port.obligation(mixed, 3)
        routes = [{"query": k, "clock_port": {"world": MID, "root": port_root, "component": k}}
                  for k in clock_port.METHODS]
        halves = []
        for i in range(2):
            donor = 603 + i
            mesh.invoke(DONOR, {"op": "publish-witnesses", "root": donor, "candidates": [i]})
            offer = {"query": "choose", "argument": address, "root": donor, "claim": claim,
                     "clock_choice": {"world": MID, "root": port_root}, "ask": {"world": DONOR, "root": donor}}
            cut = [*routes, offer]
            saved = rpc(mesh, "start-environment-query", branch=donor, source=clocks.source(),
                        query="reconstruct", argument=5, cut=cut, **({"archive": suspended["archive"]} if i else {}))
            if i == 0:
                suspended = rpc(mesh, "seal-environment-query", branch=donor, root=605, ticket=saved["ticket"])
            assert saved["pending"][-1] == ["choose", address]
            filled = mesh.receive_environment_witness(mesh.send_environment_witness(MID, donor, saved["ticket"]))
            halves.append(rpc(mesh, "seal-environment-query", branch=donor, root=606 + i, ticket=filled["ticket"]))
    with Mesh({MID: desks[MID]}) as mesh:
        assets = []
        for idx, seal in enumerate([first, *halves]):
            bought = 2 if idx == 0 else 3
            assets.append(publish(mesh, 611 + idx, port_root, buys=[{"seal": seal["root"],
                                 "method": "choose", "cases": [bought]}]))
        same = publish(mesh, 614, port_root, imports=[{"section": assets[i]["root"]} for i in (0, 1, 0)])
        assert clause(same, 2)["status"] == 3 and clause(same, 3)["status"] == 2
        assert len(clause(same, 2)["rows"]) == 1  # Re-importing the same proof is idempotent.

        # Relax this observer's clock to identify one tick with idle. The two
        # previously free classes 2 and 3 meet in the receiving class 2.
        old = mixed["source"]["after"]
        new = dict(old, equations=[[[1], []]])
        base = rpc(mesh, "publish-clock-port", root=615, before=mixed["source"]["before"], after=new,
                   generators=[[1]], carry={"return": 0}, predicate={"return": False})
        along = rpc(mesh, "publish-clock-port", root=616, before=old, after=new, generators=[[1]],
                    carry={"return": p}, predicate={"return": False})
        assert along["comparison"]["observable_square"] is None
        def moved(indices):
            return [{"section": assets[i]["root"], "along": [616]} for i in indices]
        point_two = {"eq": [p, 2]}
        agreed = publish(mesh, 617, base["root"], imports=moved((0, 2)), mode="any", visible=point_two)
        mixed_class = clause(agreed, 2)
        assert (mixed_class["visible"], mixed_class["size"], mixed_class["status"]) == (1, 4, 3)
        assert [row[1] for row in mixed_class["rows"]] == [1, 1]
        conflict = publish(mesh, 618, 615, imports=moved((0, 1)), mode="any", visible=point_two)
        assert clause(conflict, 2)["status"] == 4
        hidden = publish(mesh, 619, 615, imports=moved((0, 2)), mode="all", visible=point_two)
        assert clause(hidden, 2)["status"] == 0 and not hidden["proofs"]
        try:
            publish(mesh, 620, 615, imports=moved((0, 2)), mode="strict", visible=point_two)
        except ValueError as e:
            if "splits class 2" not in str(e):
                raise
        else:
            raise AssertionError("strict culling admitted a mixed class")

        visit = dict(source=ui.source(), query="visit", argument=[2, 0])
        parked = rpc(mesh, "start-environment-query", branch=621, cut=pins(hidden), **visit)
        assert parked["pending"][-1] == ["evidence", [2, 0]]
        widened = rpc(mesh, "renew-environment-query", branch=621, ticket=parked["ticket"], cut=pins(agreed))
        assert widened["pending"][-1] == ["choose", [2, 3]]
        image = rpc(mesh, "seal-environment-query", branch=621, root=621, ticket=widened["ticket"])
        visits = []
        for n, (_, _, token) in enumerate(mixed_class["rows"]):
            clue = agreed["proofs"][token]
            index = int(token, 16)
            selector = table(mesh, "choose", [2, 3], [True, [n, index]], 625 + n)
            address = [index, [clue["root"], [True, 616]]]
            detail = table(mesh, "open-payment", address, clue["root"], 627 + n)
            opened = rpc(mesh, "start-environment-query", branch=625 + n, cut=[*pins(agreed), selector, detail],
                         archive=image["archive"], **visit)
            assert opened["value"] == [3, [ui.OPENED, clue["root"]]]
            visits.append(clue["root"])
        assert set(visits) == {first["root"], halves[1]["root"]}
    return {"old_sections": [s["root"] for s in assets], "distinct_before_merge": [2, 3],
            "agreed_after_merge": [r[:2] for r in mixed_class["rows"]],
            "conflicting_after_merge": [r[:2] for r in clause(conflict, 2)["rows"]],
            "hidden_at": parked["pending"][-1], "widened_at": widened["pending"][-1],
            "opened_payment_seals": visits}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        clocks.exercise(path, clocks.fund(path))
        print(json_words.dumps(exercise(path), indent=2))
