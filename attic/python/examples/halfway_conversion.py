"""Carry a partially checked request key to a vat with a growing fiber."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import members
from runtime.mesh import Mesh

SOURCE = ROOT / "calculus/examples/grow-request.json"
ORIGIN, RECEIVER = 1, 2
ORIGINAL, SEALED = 10, 70
CASE, KEY, WARRANT = 3, 13, 100
REPLY_ROOT = 80
DESTINATION_WARRANT = [1, KEY, WARRANT + 1]

# The same resident and arms run twice. It reads the same two replies and
# returns the clock code. That value selects its callback for the new case.
PRODUCER = [
    {"ask": {"key": 10, "cases": [], "default": 1}},
    {"ask": {"key": 20, "cases": [], "default": 2}},
    {"return": {"bias": 0, "reply": 0, "clock": 1}},
]
ARMS = [
    {"value": 5, "term": {"add": [{"var": 2}, {"lit": 10}]}},
    {"value": 6, "term": {"add": [{"var": 2}, {"lit": 20}]}},
]
RUNS = (
    (20, 81, [1, 0], 5, 10, 201),
    (21, 82, [0, 1], 6, 20, 203),
)


def expect(result, status, **fields):
    if result.get("status") != status or any(result.get(key) != value for key, value in fields.items()):
        raise ValueError(f"expected {status} with {fields}, received {result}")
    return result


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{world}.sqlite").exists() for world in (ORIGIN, RECEIVER)):
        raise ValueError("capture needs fresh journals for both vats")
    request = load(SOURCE)
    source_facts = request.pop("facts")
    request.update(fresh=[], seams=[], select={"old": 2}, reply=999)
    with Mesh(members(directory, (ORIGIN, RECEIVER))) as mesh:
        mesh.invoke(ORIGIN, {"op": "growth-cut", "version": 0, "facts": source_facts})
        captured = expect(mesh.invoke(ORIGIN, {"op": "start-conversion", "branch": ORIGINAL,
                                              "request": request, "count": 1}),
                          "captured", count=1, checked=[1])
        # The receiving vat initially knows only the source and destination
        # warrants. It can issue both requests before admitting any reply.
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 0,
                               "facts": [[0, KEY, WARRANT], DESTINATION_WARRANT]})
        replies, parked = [], []
        for version, (branch, root, marks, code, _, actual) in enumerate(RUNS):
            rows = [[10, 7, marks[0]], [20, 41, marks[1]]]
            # Each history lives at its own immutable root on the receiving vat.
            # The producer must obtain the two replies in program order.
            mesh.invoke(RECEIVER, {"op": "publish-capsule-replies", "root": branch, "facts": rows})
            pins = [{"key": row[0], "world": RECEIVER, "root": branch} for row in rows]
            mesh.invoke(ORIGIN, {"op": "capsule-cut", "version": version, "pins": pins, "facts": [], "grants": []})
            mesh.invoke(ORIGIN, {"op": "start-capsule", "branch": branch, "program": PRODUCER})
            expect(mesh.advance(ORIGIN, branch), "parked", key=20, prefix=rows[:1])
            producer = expect(mesh.advance(ORIGIN, branch), "value", prefix=rows, value=code)
            mesh.invoke(ORIGIN, {"op": "publish-run-callback", "branch": branch,
                                 "root": root, "case": CASE, "arms": ARMS})
            admission = mesh.carry_conversion(ORIGIN, ORIGINAL, SEALED, RECEIVER, branch,
                                              select={"fresh": CASE}, extension={"fresh": [CASE], "seams": []},
                                              providers=[{"case": CASE, "world": ORIGIN, "root": root}],
                                              reply_provider={"world": ORIGIN, "root": REPLY_ROOT})
            image = mesh.invoke(RECEIVER, {"op": "inspect", "branch": branch})
            if image["frame"] != captured["frame"]:
                raise ValueError(f"branch {branch} did not receive the original conversion frame")
            parked.append({"producer": producer, "callback_root": root, "admission": admission})
            replies.append({"offer": [KEY, 0, 1, code, WARRANT, WARRANT + 1], "reply": actual})
        mesh.invoke(ORIGIN, {"op": "publish-conversion-replies", "root": REPLY_ROOT, "replies": replies})

        tickets, offers = [], []
        for branch, _, _, code, _, _ in RUNS:
            supplier = mesh.send_callback(RECEIVER, branch)
            issued = expect(mesh.receive_callback(supplier), "issued",
                            offer=[KEY, 0, 1, code, WARRANT, WARRANT + 1])
            offers.append(issued["offer"])
            tickets.append(mesh.send_conversion_reply(RECEIVER, branch))
        # The origin has answered both addressed offers. The receiving vat
        # withdraws the outbound warrant before retrieving either reply.
        # Incoming 203 pulls back to 202 in the source telescope.
        facts = [row for row in source_facts if row != DESTINATION_WARRANT] + [[3, KEY, 203], [2, KEY, 202]]
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 1, "facts": facts})
        refused = [expect(mesh.receive_conversion_reply(ticket), "missing-facts",
                          missing_facts=[DESTINATION_WARRANT]) for ticket in tickets]
        return {"captured": captured, "archived_reply": request["reply"], "admissions": parked,
                "offers": offers, "tickets": tickets, "revoked": refused}


def resume(directory):
    if not (directory / f"{RECEIVER}.sqlite").is_file():
        raise ValueError("expected the receiving vat's captured journal")
    with Mesh(members(directory, (RECEIVER,))) as mesh:
        cut = mesh.invoke(RECEIVER, {"op": "growth-cut"})
        if cut["version"] == 2:
            mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 2,
                                   "facts": [*cut["facts"], DESTINATION_WARRANT]})
        elif cut["version"] != 3:
            raise ValueError(f"unexpected receiver cut {cut['version']}")
        returns = []
        for branch, root, marks, code, bias, actual in RUNS:
            result = expect(mesh.advance(RECEIVER, branch), "returned", key=KEY, value=code + bias,
                            clock_code=code, warrant=WARRANT + 1, reply=actual, source_reply=actual - 1)
            state = mesh.invoke(RECEIVER, {"op": "inspect", "branch": branch})
            receipt = state["answer"]
            if receipt["question"]["offer"] != [KEY, 0, 1, code, WARRANT, WARRANT + 1] or receipt["reply"] != actual:
                raise ValueError("settled reply does not match its pinned offer")
            events = state["events"]
            donation, = (event["reply"] for event in events if event["op"] == "receive-callback")
            run = donation["run"]
            if (run["program"] != PRODUCER or run["arms"] != ARMS or donation["question"]["root"] != root
                    or [row[2] for row in run["prefix"]] != marks or run["terminal"]["value"] != code):
                raise ValueError("callback has a different producer or clock history")
            evidence = run["evidence"]
            if [offer["row"] for offer in evidence] != [[10, 7, marks[0]], [20, 41, marks[1]]]:
                raise ValueError("the published run lost one of its two historical replies")
            for slot, offer in enumerate(evidence):
                q = offer["question"]
                if (q["world"], q["root"], q["caller"], q["branch"], q["slot"], q["key"]) != (
                        RECEIVER, branch, ORIGIN, branch, slot, offer["row"][0]):
                    raise ValueError("historical reply belongs to a different publication or call")
            if sum(event["op"] == "conversion-return" for event in events) != 1:
                raise ValueError("expected one settled continuation per receiving branch")
            returns.append({"origin": state["origin"], "callback_run": run,
                            "reply_receipt": receipt, "result": result})
        return returns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="publish the half-checked frame and transfer its custody")
    mode.add_argument("--resume", type=Path, help="resume using only the receiving vat")
    mode.add_argument("--directory", type=Path, help="retain the two vat journals")
    args = parser.parse_args()
    if args.capture is not None:
        result = capture(args.capture)
    elif args.resume is not None:
        result = resume(args.resume)
    elif args.directory is not None:
        result = {"capture": capture(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as directory:
            path = Path(directory)
            result = {"capture": capture(path), "resume": resume(path)}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
