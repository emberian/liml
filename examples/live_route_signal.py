"""Let an actual dependent callback choose which paid route a staged write enacts.

Run with python3 examples/live_route_signal.py on a configured Agda/Candle
host. MID evaluates the authored callback. HOME supplies two missing Ground
proofs. A separate donor supplies only a rank accepted on the resulting
route branch. The saved route program has no input for an operator-chosen bit.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.authored_resident import _perform as call, _var as var
from examples import clock_section, common_route_repair, generative_vats as gen
from examples import presented_clock_port as clocks, reopen_selected_proof
from examples.scoped_family import policy, set_cut
from examples.scoped_itinerary import DONOR, HOME, MID, members
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


PLAN, ATOM, REPLY = 680, 19, 9
OWNER, FRAME, FACTS, RANKS = 1200, 1201, 1202, 1203
PRODUCER, ROUTE = 1204, 1205


def invoke(mesh, op, **kwargs):
    return mesh.invoke(MID, {"op": op, **kwargs})


def publish_plan(mesh):
    # This is the shared_observation_strategy root 680. Both original
    # subscribers must accept the same physical rank at the current section.
    inspect = call("inspect", ATOM, "switch", {"return": {"eq": [
        var("switch"), {"eq": [var("new-ordinal"), 1]}]}})
    obligations = [{"case": n + 30, "section": 631, "position": 2, "ordinal": n, "accept": pred}
                   for n, pred in enumerate(({"return": True}, inspect))]
    plan = invoke(mesh, "publish-section-strategy", root=PLAN, current=671, position=2, obligations=obligations)
    assert plan["plan"]["uniform"] == [] and plan["plan"]["worldwise"]
    assert plan["plan"]["nodes"][plan["plan"]["root"]]["ask"] == ATOM
    return plan["stamp"]


def receiving_grants():
    return dict(policy(*gen.ISSUE, [0, 20, 6]), proof_rules=[
        {"ground": fact[:2], "provider": {"world": HOME, "root": FACTS}, "cases": [[case, [fact[2]]]]}
        for case, fact in enumerate((gen.REMOTE, gen.RETURNED), 61)])


def producer_source():
    signature = {"callback": ("Nat", "Nat")}
    bit = call("callback", var("reply"), "ticket", {"if": [
        {"eq": [var("ticket"), 8]}, {"return": 1}, {"return": 0}]})
    resident = OperationProgram.compile({"reply": "Nat"}, signature, "Nat", bit)
    return {"leaves": signature, "programs": [["callback-bit", resident.source()]]}


def select(mesh, offer):
    return invoke(mesh, "select-generative", branch=FRAME, ticket=offer["ticket"], reply=REPLY)


def start_route(mesh, frame, producer, route):
    receipt = {"world": MID, "branch": FRAME, "selection": frame["selection"], "component": "callback"}
    source = invoke(mesh, "start-environment-query", branch=producer, source=producer_source(),
                    query="callback-bit", argument=REPLY, cut=[{"query": "callback", "generative": receipt}])
    pin = invoke(mesh, "pin-environment-query", branch=producer)
    parent = invoke(mesh, "start-section-strategy", root=PLAN, branch=route, query="dispatch",
                    observations=[{"atom": ATOM, "signal": pin}], donor={"world": DONOR, "root": RANKS})
    assert source["pending"][-1] == ["callback", REPLY] and parent["pending"][-1][0] == "inspect"
    # A historical fallback bit at the rank donor would defeat the signal.
    gen.rejected("no selected witness donor", lambda: mesh.send_environment_witness(MID, route, parent["ticket"]))
    return source, pin, parent


def stage(mesh, branch, query):
    guard = {"history": 651, "level": 0, "group": 0, "key": branch, "quantifier": "all",
             "cite": [], "query": query}
    invoke(mesh, "start", branch=branch, program=[{"stage": guard}, {"regraft": {}}])
    invoke(mesh, "grant", branch=branch, key=branch)
    assert mesh.advance(MID, branch)["op"] == "stage"
    assert mesh.advance(MID, branch)["op"] == "await-query"


def candle_events(mesh, paid):
    explained = invoke(mesh, "explain-generative", branch=FRAME, ticket=paid["ticket"])
    receipts = [p["receipt"] for p in explained["premises"] if p["via"] == "candle"]
    assert [p["fact"] for p in receipts] == [gen.REMOTE, gen.RETURNED]
    assert all((p["question"]["world"], p["question"]["root"]) == (HOME, FACTS)
               and p["event_sha256"] == p["proof"]["event_sha256"] for p in receipts)
    return [p["event_sha256"] for p in receipts]


def run_until_write_ready(mesh, source, pin, parent, writer, *, bit, hop):
    """Drive only the parent ticket. Inspect the resulting addressed moves as evidence."""
    producer, route = source["ticket"]["branch"], parent["ticket"]["branch"]
    ticket = parent["ticket"]
    turns, facts, refreshed = [], [], {}
    while True:
        move = mesh.advance_environment_query(MID, route, ticket)
        kind = move["next"]
        turns.append(kind)
        if kind == "done":
            solved = move["result"]
            break
        op, result, ticket = move["performed"], move["result"], move["consumer"]
        if kind == "generative":
            assert op["donor"] == {"world": HOME, "root": FACTS}
            assert op["path"] == [route, producer] and op["address"] == ["callback", REPLY]
            facts.append(op["fact"])
            if result["status"] == "done":
                paid = result
                # Newly arrived evidence keeps a pre-staged write parked.
                waiting = mesh.advance(MID, writer)
                assert waiting["op"] == "await-query" and waiting["refresh"] == source["ticket"]
        elif kind == "refresh":
            refreshed[op["ticket"]["branch"]] = result
            if op["ticket"]["branch"] == producer:
                waiting = mesh.advance(MID, writer)
                assert waiting["op"] == "await-query" and waiting["refresh"] == parent["ticket"]
        elif kind == "witness":
            assert op["donor"] == {"world": DONOR, "root": RANKS}
            assert op["path"] == [route] and op["address"][0] == "choose"
        else:
            raise AssertionError(f"unhandled route frontier {kind}")
    assert turns == ["generative", "generative", "refresh", "refresh", "witness", "done"]
    assert facts == [gen.REMOTE, gen.RETURNED] and list(refreshed) == [producer, route]
    current = refreshed[producer]
    assert current["value"] == bit and current["reads"] == [["callback", REPLY]]
    assert refreshed[route]["pending"][-1][0] == "choose"
    assert invoke(mesh, "pin-environment-query", branch=producer) == pin
    assert solved["value"] == [True, hop]
    seal = invoke(mesh, "seal-environment-query", branch=route, ticket=solved["ticket"], root=route)
    nodes = {node["name"]: node for node in seal["archive"]["nodes"] if node["name"] in ("inspect", "choose")}
    assert nodes["inspect"]["value"] == bit and nodes["choose"]["value"] == bit
    # The parent primitive cites the actual producer judgment and derivation.
    assert nodes["inspect"]["origin"][-2:] == [current["statement"], current["proof"]]
    return paid, candle_events(mesh, paid), solved, turns


def run(directory):
    """Use the paid sections of common_route_repair and local, independently addressed vats."""
    desks = members(Path(directory))
    members_here = {world: desks[world] for world in (MID, HOME, DONOR)}
    authored = json_words.loads(gen.SOURCE.read_text())
    with Mesh(members_here) as mesh:
        stamp = publish_plan(mesh)
        owner = gen.open_scope(mesh, MID, OWNER, receiving_grants())
        mesh.invoke(HOME, {"op": "publish-witnesses", "root": FACTS, "candidates": [8, 9]})
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": RANKS, "candidates": [1, 0]})
        original = invoke(mesh, "publish-generative-source", presentation={
            "source": authored, "occurrence": [], "extension": [True]})
        offer = invoke(mesh, "issue-generative", branch=FRAME, root=original["root"], owner=owner["ticket"])
        pending = select(mesh, offer)
        first = start_route(mesh, pending, PRODUCER, ROUTE)
        assert first[2]["pending"][-1] == ["inspect", [stamp, ATOM]]
        for writer in (1210, 1211):
            stage(mesh, writer, ROUTE)

    with Mesh(members_here) as mesh:
        complete, first_events, result, turns = run_until_write_ready(mesh, *first, 1210, bit=1, hop=630)
        assert complete["result"] == [3, 10, 10, 9, 8, 8, 3]
        write = mesh.advance(MID, 1210)["target"]
        assert write["value"] == 630 and write["query"]["proof"] == result["proof"]

        # Recompile the same source against an extended clock and captured
        # environment. The transported reply still lands on ticket 8, but
        # the new closure selects the earlier captured ticket 4.
        grown = json_words.loads(gen.GROWN.read_text())
        grown["arguments"][0][2] = ["slot", 2]
        replacement = invoke(mesh, "publish-generative-source", presentation={
            "source": authored, "occurrence": [], "extension": [True, False], "regraft": grown})
        offer = invoke(mesh, "reissue-generative", branch=FRAME, root=replacement["root"],
                       owner=owner["ticket"], ticket=complete["ticket"])
        changed = select(mesh, offer)
        stale = mesh.advance(MID, 1211)
        assert stale["reason"] == "query-revoked" and invoke(mesh, "target", key=1211) is None
        second = start_route(mesh, changed, PRODUCER + 2, ROUTE + 2)
        for writer in (1212, 1213):
            stage(mesh, writer, ROUTE + 2)

    with Mesh(members_here) as mesh:
        complete, second_events, result, _ = run_until_write_ready(mesh, *second, 1212, bit=0, hop=616)
        assert complete["result"] == [3, 10, 10, 9, 8, 4, 5]
        assert set(first_events).isdisjoint(second_events)
        write = mesh.advance(MID, 1212)["target"]
        assert write["value"] == 616 and write["query"]["proof"] == result["proof"]
        set_cut(mesh, MID, OWNER, owner, receiving_grants(), policy())

    # Only MID is live. The old proofs remain archived while the receiving
    # query writer rechecks every reached mutable owner at its own commit.
    with Mesh({MID: desks[MID]}) as mesh:
        revoked = mesh.advance(MID, 1213)
        assert revoked["reason"] == "query-revoked" and invoke(mesh, "target", key=1213) is None
        assert [invoke(mesh, "target", key=k)["value"] for k in (1210, 1212)] == [630, 616]
    return {"atom": ATOM, "incoming_reply": REPLY, "transported_reply": 8, "callbacks": [8, 4], "turns": turns,
            "signals": [1, 0], "selected_route_hops": [630, 616], "receipt_events": [first_events, second_events],
            "after_callback_reissue": stale["reason"], "after_callback_owner_revocation": revoked["reason"]}


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        clocks.exercise(path, clocks.fund(path))
        clock_section.exercise(path)
        reopen_selected_proof.exercise(path)
        common_route_repair.exercise(path)
        print(json_words.dumps(run(path), indent=2))
