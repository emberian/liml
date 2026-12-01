"""A merged class must satisfy both saved continuations with one Candle-certified route."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.authored_resident import _pair as pair, _perform as call, _var as var
from calculus.section_reopen import WRITE, declaration, fst, snd
from examples import clock_section as sections, presented_clock_port as clocks, reopen_selected_proof
from examples.scoped_itinerary import DONOR, MID, members
from runtime import clock_section, json_words, section_repair
from runtime.mesh import Mesh


def client():
    address = var("address")
    methods = {**section_repair.METHODS, "choose": (clock_section.PAIR, "Nat"),
               "step": clock_section.METHODS["step"]}
    reject = {"return": pair(False, 0)}
    ordinal = fst(snd(var("row")))
    use = call("step", pair(snd(address), pair(ordinal, 0)), "hop", {"return": var("hop")})
    resolve = call("resolve", pair(fst(address), var("rank")), "row", {"if": [fst(var("row")), use, reject]})
    body = call("possible", fst(address), "live",
                {"if": [var("live"), call("choose", address, "rank", resolve), reject]})
    return {"leaves": methods, "programs": [declaration("continue", "address", clock_section.PAIR, methods, WRITE, body)]}


def exercise(directory):
    desks = members(directory)
    def request(mesh, op, **kw):
        return mesh.invoke(MID, {"op": op, **kw})
    def obligation(label, ordinal, accept):
        return {"case": label, "section": 631, "position": 2, "ordinal": ordinal, "accept": accept}
    def quote(mesh, root, obligations):
        return request(mesh, "publish-section-repair", root=root, current=671, position=2, obligations=obligations)
    # The dispatcher needs its old first hop; an indicator only needs its old reading.
    same_hop = call("old-hop", 0, "old", call("new-hop", 0, "new", {"return": {"eq": [var("old"), var("new")]}}))
    same_bit = {"return": {"eq": [var("old-reading"), var("new-reading")]}}
    def open_repair(mesh, offer, branch, donor):
        pin = {"world": MID, "root": offer["root"]}
        cut = [{"query": k, "section_repair": {**pin, "method": k}} for k in section_repair.METHODS]
        cut.append({"query": "step", "clock_section": {"world": MID, "root": 671, "component": "step"}})
        cut.append({"query": "choose", "argument": offer["address"], "claim": offer["claim"], "root": donor,
                    "ask": {"world": DONOR, "root": donor}, "shared_route": pin})
        return request(mesh, "start-environment-query", query="continue", argument=offer["address"],
                       branch=branch, source=client(), cut=cut)
    with Mesh({MID: desks[MID]}) as mesh:
        source = request(mesh, "root-info", root=616)["source"]["after"]
        request(mesh, "publish-clock-port", root=670, before=source, after=source, generators=[[1]],
                carry={"return": var("position")}, predicate={"return": False})
        target = request(mesh, "publish-clock-section", root=671, port=615, spends=[],
                         imports=[{"section": 631, "along": [670]}], frustum={"mode": "strict", "resident": {"return": True}})
        old = request(mesh, "root-info", root=631)
        old_tokens = [r[2] for r in clock_section.selected_class(old, 2)["rows"]]
        new_tokens = [r[2] for r in clock_section.selected_class(target, 2)["rows"]]
        assert set(old_tokens).isdisjoint(new_tokens)
        coherent = quote(mesh, 672, [obligation(11, 0, same_bit), obligation(12, 1, same_hop)])
        conflict = quote(mesh, 673, [obligation(11, 0, same_hop), obligation(12, 1, same_hop)])
        assert coherent["claim"]["cases"] == [[11, [0, 1]], [12, [1]]]
        assert coherent["common"] == [1] and coherent["rejected"] == [[0, 12]]
        assert conflict["claim"]["cases"] == [[11, [0]], [12, [1]]]
        assert conflict["common"] == [] and conflict["rejected"] == [[0, 12], [1, 11]]
        no = open_repair(mesh, conflict, 674, 679)
        assert no["value"] == [False, 0] and all(name != "choose" for name, _ in no["reads"])
        waiting = open_repair(mesh, coherent, 675, 676)
        assert waiting["pending"][-1] == ["choose", coherent["address"]]
        program = [{"stage": {"history": 651, "level": 0, "group": 0, "key": 678,
                              "quantifier": "all", "cite": [], "query": 675}}, {"regraft": {}}]
        request(mesh, "start", program=program, branch=677)
        request(mesh, "grant", branch=677, key=678)
        assert mesh.advance(MID, 677)["op"] == "stage" and mesh.advance(MID, 677)["op"] == "await-query"
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 676, "candidates": [0, 1]})
        delivery = mesh.send_environment_witness(MID, 675, waiting["ticket"])
        got = mesh.receive_environment_witness(delivery)
        assert got["value"] == [True, 630]
        assert mesh.receive_environment_witness(delivery)["duplicate"]
    # The witness supplier has disconnected before the owner commits.
    with Mesh({MID: desks[MID]}) as mesh:
        written = mesh.advance(MID, 677)["target"]
        assert written["value"] == 630 and written["query"]["proof"] == got["proof"]
    return {"options": coherent["claim"]["cases"], "paid_rank": 1, "first_hop": written["value"],
            "incompatible": conflict["claim"]["cases"], "rejection_witnesses": conflict["rejected"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        clocks.exercise(path, clocks.fund(path))
        sections.exercise(path)
        reopen_selected_proof.exercise(path)
        print(json_words.dumps(exercise(path), indent=2))
