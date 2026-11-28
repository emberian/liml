"""Resume a checked dependent callback when a second vat supplies the missing facts.

Run with python3 examples/generative_vats.py on a host with Agda, cubical-0.9
and Candle configured. The source vat publishes ordinary authored syntax.
The CakeML worker computes the debts; the donor chooses its witness from
its own catalog and the receiver replays the Candle certificate. After the
regraft, a fresh cut supplies standing grants for both ticket facts. Two
writers stage against that cut, and recutting its owner blocks the second.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_family import policy, set_cut
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram


SOURCE = Path(__file__).resolve().parents[1] / "calculus/examples/generative-capture.json"
GROWN = SOURCE.with_name("generative-grown-cut.json")
HOME, DONOR = 1, 2
SCOPE, FRAME, CHILD_SCOPE, CHILD, QUERY, CATALOG = 10, 20, 30, 21, 40, 50
ISSUE = [[0, 10, 4], [1, 10, 5]]
REMOTE, RETURNED = [1, 10, 9], [0, 10, 8]


def authority():
    return dict(policy(*ISSUE, [0, 20, 6]), proof_rules=[
        {"ground": fact[:2], "provider": {"world": DONOR, "root": CATALOG},
         "cases": [[case, [fact[2]]]]}
        for case, fact in enumerate((REMOTE, RETURNED), 61)])


def open_scope(mesh, world, branch, grants):
    key = OperationProgram.compile({"key": "Nat"}, {}, "Nat", {"return": var("key")})
    scope = {"setup": [], "client": {"at": [world, branch], "program": key.source(),
                                     "values": {"key": 10}, "links": {}}}
    return mesh.invoke(world, {"op": "start-scoped", "branch": branch, "source": scope,
                               "replay_policy": grants, "live_policy": grants})


def publish(mesh, source, **cut):
    presentation = {"source": source, **cut}
    return mesh.invoke(HOME, {"op": "publish-generative-source", "presentation": presentation})["root"]


def select(mesh, head):
    return mesh.invoke(HOME, {"op": "select-generative", "branch": FRAME, "ticket": head["ticket"], "reply": 9})


def readout(mesh, cut, branch=QUERY, *, protect=False):
    signature = {"read": ("Nat", "Nat")}
    payload = {"add": [100, var("callback")]}
    result = {"pair": [{"eq": [var("callback"), 4]}, payload]} if protect else payload
    body = call("read", var("reply"), "callback", {"return": result})
    score = OperationProgram.compile({"reply": "Nat"}, signature, ("Pair", "Bool", "Nat") if protect else "Nat", body)
    source = {"leaves": signature, "programs": [["readout", score.source()]]}
    return mesh.invoke(HOME, {"op": "start-environment-query", "branch": branch, "stage": 2,
                              "source": source, "query": "readout", "argument": 9, "cut": cut})


def guarded_writes(mesh, cut, owner, live):
    # Both writes have their own key and grant. They cite the same completed
    # judgment that the regrafted callback returned ticket 4.
    gate = readout(mesh, cut, QUERY + 2, protect=True)
    assert gate["value"] == [True, 104]
    history = 75
    mesh.invoke(HOME, {"op": "publish-history", "root": history, "events": [], "edges": []})
    for writer, key in ((52, 62), (53, 63)):
        stage = {"history": history, "level": 0, "group": 0, "quantifier": "all",
                 "query": QUERY + 2, "key": key, "cite": []}
        mesh.invoke(HOME, {"op": "start", "branch": writer, "program": [{"stage": stage}, {"regraft": {}}]})
        mesh.invoke(HOME, {"op": "grant", "branch": writer, "key": key})
        assert mesh.advance(HOME, writer)["op"] == "stage"
    accepted = mesh.advance(HOME, 52)["target"]
    assert accepted["value"] == 104 and accepted["query"]["proof"] == gate["proof"]
    set_cut(mesh, HOME, SCOPE, owner, live, policy())
    refusal = mesh.advance(HOME, 53)
    assert refusal["reason"] == "query-revoked" and mesh.invoke(HOME, {"op": "target", "key": 63}) is None
    return {"committed": accepted["value"], "refused": refusal["reason"]}


def rejected(reason, action):
    try:
        action()
    except ValueError as error:
        if reason not in str(error):
            raise
        return str(error)
    raise AssertionError("an expired selection was accepted")


def run(directory):
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (HOME, DONOR)}
    kernel = str(native_worker())
    for member in members.values():
        member["argv"].extend(["--kernel", kernel])
    authored = json_words.loads(SOURCE.read_text(encoding="utf-8"))
    with Mesh(members) as mesh:
        owner = open_scope(mesh, HOME, SCOPE, authority())
        recipient = open_scope(mesh, DONOR, CHILD_SCOPE, policy(*ISSUE))
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [8, 9]})
        original = publish(mesh, authored, occurrence=[], extension=[True])
        delayed = publish(mesh, authored, occurrence=[], extension=[True, False])

        issued = mesh.invoke(HOME, {"op": "issue-generative", "branch": FRAME,
                                    "root": original, "owner": owner["ticket"]})
        pending = select(mesh, issued)
        assert pending["debts"] == [REMOTE, RETURNED]
        cut = [{"query": "read", "generative": {"world": HOME, "branch": FRAME,
                                                 "selection": pending["selection"], "component": "callback"}}]
        waiting = readout(mesh, cut)
        assert waiting["status"] == "pending" and waiting["pending"][-1] == ["read", 9]
        question = mesh.send_generative(HOME, FRAME, pending["ticket"], REMOTE)
        assert question["candidate"] == 9 and question["world"] == DONOR

    # Restart the router after the donor has recorded its independently
    # issued proof. The receiver still owes the transported home ticket.
    with Mesh(members) as mesh:
        partial = mesh.receive_generative(question)
        assert partial["debts"] == [RETURNED]
        complete = mesh.route_generative(HOME, FRAME, partial["ticket"], RETURNED)
        assert complete["status"] == "done" and complete["result"] == [3, 10, 10, 9, 8, 8, 3]
        explanation = mesh.invoke(HOME, {"op": "explain-generative", "branch": FRAME, "ticket": complete["ticket"]})
        standing = [row["fact"] for row in explanation["premises"] if row["via"] == "standing"]
        proved = [row["receipt"] for row in explanation["premises"] if row["via"] == "candle"]
        assert explanation["result"] == complete["result"] and len(explanation["premises"]) == 4
        assert standing == ISSUE and [proof["fact"] for proof in proved] == [REMOTE, RETURNED]
        assert all(proof["question"]["world"] == DONOR and proof["question"]["root"] == CATALOG
                   and proof["event_sha256"] == proof["proof"]["event_sha256"] for proof in proved)
        observed = mesh.invoke(HOME, {"op": "renew-environment-query", "branch": QUERY,
                                      "ticket": waiting["ticket"], "cut": cut})
        assert observed["status"] == "done" and observed["value"] == 108

        child = mesh.carry_generative(HOME, FRAME, 70, DONOR, CHILD, recipient["ticket"])
        assert child["status"] == "pending" and child["debts"] == [REMOTE, RETURNED]
        assert mesh.invoke(HOME, {"op": "generative-info", "branch": FRAME})["result"] == complete["result"]

        # The extra idle move leaves both ticket transports equal. It changes
        # the clock history and with it the exact question the donor must sign.
        changed = mesh.invoke(HOME, {"op": "reissue-generative", "branch": FRAME,
                                     "ticket": complete["ticket"], "root": delayed, "owner": owner["ticket"]})
        later = select(mesh, changed)
        stale = rejected("question issued for this selection", lambda: mesh.receive_generative(question))
        assert later["debts"] == [REMOTE, RETURNED]

        # This donor answer is authentic for the new clock. Withdraw the
        # receiver's standing permit while the answer is still in the mailbox.
        fresh = mesh.send_generative(HOME, FRAME, later["ticket"], REMOTE)
        assert fresh["claim"] != question["claim"]
        withdrawn = set_cut(mesh, HOME, SCOPE, owner, authority(), policy())
        revoked = rejected("owner changed cut", lambda: mesh.receive_generative(fresh))
        expired = mesh.invoke(HOME, {"op": "generative-info", "branch": FRAME})
        assert expired["status"] == "authority-changed" and expired["result"] is None

        # Restore the facts at a fresh cut. The same callback returns 8, and
        # the native receipt now records the extra idle tick in its clock word.
        restored_policy = policy(*ISSUE, REMOTE, RETURNED)
        restored = set_cut(mesh, HOME, SCOPE, withdrawn, restored_policy, restored_policy)
        rebased = mesh.invoke(HOME, {"op": "reissue-generative", "branch": FRAME, "ticket": expired["ticket"],
                                     "root": delayed, "owner": restored["ticket"]})
        replay = select(mesh, rebased)
        assert replay["result"] == [*complete["result"][:-1], 5]

        # The regraft adds ticket 8 to the source telescope. Its replacement
        # closure picks ticket 4 from the older environment under the lambda.
        grown = json_words.loads(GROWN.read_text(encoding="utf-8"))
        grown["arguments"][0][2] = ["slot", 2]
        regrafted = publish(mesh, authored, occurrence=[], extension=[True, False], regraft=grown)
        reopened = mesh.invoke(HOME, {"op": "reissue-generative", "branch": FRAME, "ticket": replay["ticket"],
                                      "root": regrafted, "owner": restored["ticket"]})
        captured = select(mesh, reopened)
        assert captured["result"] == [3, 10, 10, 9, 8, 4, 5]
        final_cut = [{"query": "read", "generative": {"world": HOME, "branch": FRAME,
                                                       "ticket": captured["ticket"], "component": "callback"}}]
        assert readout(mesh, final_cut, QUERY + 1)["value"] == 104
        writes = guarded_writes(mesh, final_cut, restored, restored_policy)

    return {"issue_debts": pending["debts"], "after_one_proof": partial["debts"],
            "native_result": complete["result"], "derived_readout": observed["value"],
            "necessary_standing": standing, "candle_facts": [proof["fact"] for proof in proved],
            "write": writes, "fork_debts": child["debts"], "clock_rejection": stale, "revoked": revoked,
            "restored_clock_result": replay["result"], "regrafted_result": captured["result"]}


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        print(json_words.dumps(run(Path(tmp)), indent=2))
