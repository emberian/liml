"""Resume a nested, resident-defined survey operation after the author's host stops."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram

OPEN = {"default": True, "exceptions": []}


def source():
    issuer, planner, surveyor, client = [11, 0], [22, 0], [33, 0], [44, 0]

    def declaration():
        return {"declare": {"argument": "Nat", "reply": "Nat", "bind": "fresh",
                            "then": {"export": "fresh"}}}

    def send(sender, recipient, handle, alias):
        return {"kind": "send", "from": sender, "to": recipient, "handle": handle, "as": alias}

    def evaluate(at, term, alias, **links):
        return {"kind": "run", "at": at, "source": term, "values": {}, "links": links, "as": alias}

    def install(at, alias, program, **links):
        term = {"install": {"op": "operation", "handler": program.source(), "argument": "tile",
                            "as": "implementation", "then": {"export": "implementation"}}}
        return evaluate(at, term, alias, **links)

    def call(name, argument, result, body):
        return {"perform": {"op": name, "arg": argument, "bind": result, "then": body}}

    def var(name):
        return {"param": name}

    uses = ("Nat", "Nat")
    survey = OperationProgram.compile({"tile": "Nat"}, {}, "Nat",
                                      {"return": {"add": [var("tile"), 1]}})
    plan = OperationProgram.compile({"tile": "Nat"}, {"measure": uses}, "Nat",
                                    call("measure", var("tile"), "offset",
                                         {"return": {"add": [var("tile"), var("offset")]}}))
    explore = OperationProgram.compile(
        {"tile": "Nat"}, {"plan": uses, "measure": uses}, "Nat",
        call("plan", var("tile"), "next", call("measure", var("next"), "seen", {"return": var("seen")})))
    setup = [
        evaluate(issuer, declaration(), "plan-declaration"),
        evaluate(issuer, declaration(), "survey-declaration"),
        send(issuer, surveyor, "survey-declaration", "survey-at-observatory"),
        install(surveyor, "survey", survey, operation="survey-at-observatory"),
        send(surveyor, planner, "survey", "survey-at-planner"),
        send(issuer, planner, "plan-declaration", "plan-at-planner"),
        install(planner, "planner", plan, operation="plan-at-planner", measure="survey-at-planner"),
        send(planner, client, "planner", "local-plan"),
        send(surveyor, client, "survey", "local-survey"),
    ]
    return {"setup": setup, "client": {"at": client, "program": explore.source(), "values": {"tile": 7},
                                      "links": {"plan": "local-plan", "measure": "local-survey"}}}


def run(directory):
    sender, receiver, final = 71, 72, 73
    members = {i: local_member(i, directory / f"{i}.sqlite") for i in (sender, receiver, final)}

    def step(mesh, world, branch, current):
        return mesh.invoke(world, {"op": "step-scoped", "branch": branch, "ticket": current["ticket"]})

    with Mesh({sender: members[sender], receiver: members[receiver]}) as mesh:
        boot = mesh.invoke(sender, {"op": "start-scoped", "branch": 1, "source": source(),
                                    "replay_policy": OPEN, "live_policy": OPEN})
        outer = step(mesh, sender, 1, boot)
        inner = step(mesh, sender, 1, outer)
        assert len(inner["pending"]) == 2
        spent = next(g for g in outer["grants"] if g[0] == "call")
        blocked = {"default": True, "exceptions": [spent]}
        moved = mesh.carry_scoped(sender, 1, 101, receiver, 2, replay_policy=OPEN, live_policy=blocked)
        assert moved["pending"] == inner["pending"]

    with Mesh({receiver: members[receiver], final: members[final]}) as mesh:
        held = mesh.invoke(receiver, {"op": "reopen-scoped", "branch": 2})
        try:
            step(mesh, receiver, 2, held)
        except ValueError as exc:
            assert "scoped grant refused" in str(exc)
        else:
            raise AssertionError("outer revocation allowed the nested return")
        unchanged = mesh.invoke(receiver, {"op": "inspect-scoped", "branch": 2})
        assert unchanged["ticket"] == held["ticket"]
        paid = mesh.invoke(receiver, {"op": "set-scoped-authority", "branch": 2, "ticket": held["ticket"],
                                      "replay_policy": OPEN, "live_policy": OPEN})
        first_answer = step(mesh, receiver, 2, paid)
        assert first_answer["status"] == "answered" and first_answer["event"]["row"][-1] == 8
        carry = mesh.carry_scoped(receiver, 2, 202, final, 3, replay_policy=OPEN, live_policy=OPEN)

    with Mesh({final: members[final]}) as mesh:
        current = mesh.invoke(final, {"op": "reopen-scoped", "branch": 3})
        assert current["pending"] == carry["pending"]
        while current["status"] != "done":
            current = step(mesh, final, 3, current)
        rows = current["event"]["rows"]
        assert [r[-2:] for r in rows] == [[7, 8], [7, 15], [15, 16]]
        assert current["event"]["value"] == 16
        return {"captured": inner["revision"], "waiting": [a["question"] for a in inner["pending"]],
                "denied_at_receiver": spent, "withheld_ticket_unchanged": True,
                "reply_received_before_second_handoff": first_answer["event"]["row"],
                "final_only_host": final, "rows": rows, "result": current["event"]["value"]}


def main():
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))


if __name__ == "__main__":
    main()
