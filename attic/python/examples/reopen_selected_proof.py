"""Two routes carry the same paid proof into one class and authorize different actions."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus import section_reopen as client
from examples import clock_section as sections, presented_clock_port as clocks
from examples.scoped_itinerary import DONOR, MID, members
from examples.scoped_operation import var
from runtime import clock_section, json_words
from runtime.mesh import Mesh
from runtime.operation_program import encode_value


def exercise(directory):
    program, desks = client.source(), members(directory)
    def rpc(mesh, op, **kw):
        return mesh.invoke(MID, {"op": op, **kw})
    def pins(item):
        return [{"query": k, "clock_section": {"world": MID, "root": item["root"], "component": k}}
                for k in ("seek", "basis", "evidence", "reroute", "step")]
    def anchor(mesh, origin, branch):
        got = rpc(mesh, "start-environment-query", branch=branch, query="remember",
                  argument=[2, 0], source=program, cut=pins(origin))
        assert got["value"][0]
        rpc(mesh, "seal-environment-query", branch=branch, root=branch, ticket=got["ticket"])
        return got["value"][1], {"query": "saved", "historical": {"world": MID, "root": branch, "proof": got["proof"]}}
    def subset(mesh, root, legs):
        return rpc(mesh, "publish-clock-section", root=root, port=615, spends=[],
                   imports=[{"section": 611, "along": [k]} for k in legs],
                   frustum={"resident": {"return": True}, "mode": "strict"})
    def record(mesh, branch, target, query):
        program = [{"stage": {"history": 651, "level": 0, "group": 0, "key": target,
                              "quantifier": "all", "cite": [], "query": query}}, {"regraft": {}}]
        rpc(mesh, "start", program=program, branch=branch)
        rpc(mesh, "grant", branch=branch, key=target)
        assert mesh.advance(MID, branch)["op"] == "stage"
        assert mesh.advance(MID, branch)["op"] == "await-query" and rpc(mesh, "target", key=target) is None
    def run(mesh, name, branch, cut, **kw):
        return rpc(mesh, "start-environment-query", branch=branch, source=program, query=name,
                   argument=[[2, 0], 2], cut=cut, **kw)

    with Mesh({MID: desks[MID]}) as mesh:
        previous = rpc(mesh, "root-info", root=611)
        leg = rpc(mesh, "root-info", root=616)
        p = var("position")
        carry = {"if": [{"eq": [p, 2]}, 4, {"if": [{"eq": [p, 4]}, 2, p]}]}
        another = rpc(mesh, "publish-clock-port", root=630, **dict(leg["source"], carry={"return": carry}))
        assert another["comparison"]["observable_square"] is None
        single = subset(mesh, 633, [630])
        merged = subset(mesh, 631, [616, 630])
        old, remembered = anchor(mesh, previous, 634)
        shifted, chosen = anchor(mesh, single, 635)
        same = run(mesh, "reopen", 636, [*pins(merged), chosen])
        assert same["value"] == [client.EXACT, [1, shifted[0]]]
        assert not any(name == "route" for name, _ in same["reads"])
        address = [2, old]
        claim = clock_section.route_obligation(previous, merged, 2, address)
        assert claim["cases"] == [[2, [0, 1]]]
        arrivals = next(c["rows"] for c in merged["classes"] if c["representative"] == 2)
        handles = [int(token, 16) for _, _, token in arrivals]
        assert len(handles) == len(set(handles)) == 2 and old[0] not in handles
        assert all(clock_section.basis(merged["proofs"][token]) == old[1] for _, _, token in arrivals)
        rpc(mesh, "publish-history", root=651, events=[], edges=[])
        policies = []
        for n, (token, port_root, value) in enumerate(zip(handles, [616, 630], [17, 23])):
            addr = [token, [True, port_root]]
            rpc(mesh, "publish", root=645+n, entries=[[0, encode_value(client.ACTION, addr),
                                                       encode_value(client.WRITE, (True, value))]])
            policies.append(["action", addr, 645+n, 0])
        waiting = []
        for n in range(2):
            donor = 647 + n
            offer = {"query": "route", "argument": address, "root": donor, "claim": claim,
                     "section_route": {"world": MID, "root": 631, "previous": 611, "position": 2},
                     "ask": {"world": DONOR, "root": donor}}
            candidate = run(mesh, "dispatch", 637+n, [*pins(merged), remembered, offer, *policies],
                            **({"archive": archived["archive"]} if n else {}))
            assert candidate["pending"][-1] == ["route", address]
            if not n:
                archived = rpc(mesh, "seal-environment-query", branch=637, root=637, ticket=candidate["ticket"])
            record(mesh, 641+n, 653+n, 637+n)
            waiting.append(candidate["ticket"])
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        offers = []
        for n, ticket in enumerate(waiting):
            mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 647+n, "candidates": [n]})
            offers.append(mesh.send_environment_witness(MID, 637+n, ticket))
        for author in offers:
            mesh.receive_environment_witness(author)
    with Mesh({MID: desks[MID]}) as mesh:
        records = [mesh.advance(MID, b)["target"] for b in (641, 642)]
        assert [r["value"] for r in records] == [17, 23]
        assert records[0]["query"]["proof"] != records[1]["query"]["proof"]
    return {"exact_new_ordinal": same["value"][1][0], "route_options": claim["cases"],
            "same_source_receipt": old[1], "route_ports": [616, 630], "committed_values": [17, 23]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        work = Path(directory)
        clocks.exercise(work, clocks.fund(work))
        sections.exercise(work)
        print(json_words.dumps(exercise(work), indent=2))
