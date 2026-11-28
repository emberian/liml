"""Let a fresh case inherit an archived callback, then ask a vat for another.

Fresh case 7 inherits the old case's clock and continuation across their seam.
Two other runs start at the same port and select fresh case 9. Its callback returns
the observed clock code plus ten. The owner chooses a schedule when archiving
each run and checks the transported tickets against its current evidence.
"""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from runtime.mesh import Mesh, local_member

SOURCE = ROOT / "calculus/examples/grow-request.json"
OWNER, DONOR, INVENTORY = 1, 2, 80
EXACT, EXCHANGE, ARCHIVED, INHERITED, UNROUTED = 20, 21, 22, 23, 24


def members(directory):
    return {world: local_member(world, directory / f"{world}.sqlite") for world in (OWNER, DONOR)}


def park(mesh):
    request = load(SOURCE)
    facts = request.pop("facts")
    request.pop("donors")
    mesh.invoke(OWNER, {"op": "growth-cut", "version": 0, "facts": facts})

    # No provider has published code or received a question. The owner can
    # execute the inherited case now and still see the other case as a hole.
    mesh.invoke(OWNER, {"op": "archive-growth", "branch": INHERITED,
                        "request": dict(request, inherit=[[2, 7]], select={"fresh": 7})})
    inherited = mesh.advance(OWNER, INHERITED)
    if inherited.get("status") != "returned" or (inherited["clock_code"], inherited["value"]) != (3, 3):
        raise ValueError(f"inherited callback did not return the archived clock: {inherited}")
    image = mesh.invoke(OWNER, {"op": "inspect", "branch": INHERITED})
    if image["next_slot"] != 0 or any(event["op"] == "ask-callback" for event in image["events"]):
        raise ValueError("inherited callback contacted a donor")
    mesh.invoke(OWNER, {"op": "fork", "branch": INHERITED, "child": UNROUTED, "select": {"fresh": 9}})
    missing = mesh.advance(OWNER, UNROUTED)
    if missing.get("status") != "awaiting" or missing.get("missing") != [9] or missing.get("unrouted") != 9:
        raise ValueError(f"expected an outstanding obligation for fresh case 9: {missing}")

    # Case 7 would glue to the old case. Case 9 is an independent extension,
    # and its supplier is free to give it a different clock and continuation.
    callbacks = [
        {"case": 7, "clock": ["swap"], "term": {"add": [{"lit": 0}, {"var": 2}]}},
        {"case": 9, "clock": ["swap", "idle"], "term": {"add": [{"var": 2}, {"lit": 10}]}},
    ]
    mesh.invoke(DONOR, {"op": "publish-callbacks", "root": INVENTORY, "callbacks": callbacks})
    providers = [{"case": k, "world": DONOR, "root": INVENTORY} for k in request["fresh"]]
    for branch, selection, schedule in (
        (ARCHIVED, {"old": 2}, "exact"),
        (EXCHANGE, {"fresh": 9}, "exchange"),
    ):
        mesh.invoke(OWNER, {"op": "archive-growth", "branch": branch, "providers": providers,
                            "request": dict(request, select=selection, schedule=schedule)})

    old = mesh.advance(OWNER, ARCHIVED)
    if old.get("status") != "returned" or old["value"] != 3:
        raise ValueError(f"old callback did not return its clock: {old}")
    mesh.invoke(OWNER, {"op": "fork", "branch": ARCHIVED, "child": EXACT, "select": {"fresh": 9}})
    return [mesh.send_callback(OWNER, branch) for branch in (EXACT, EXCHANGE)]


def parked_ticket(mesh, branch):
    image = mesh.invoke(OWNER, {"op": "inspect", "branch": branch})
    questions = [event["question"] for event in image["events"] if event["op"] == "ask-callback"]
    if len(questions) != 1 or questions[0]["case"] != 9:
        raise ValueError(f"expected a single request for fresh case 9 in branch {branch}")
    return {key: questions[0][key] for key in ("caller", "branch", "slot", "world")}


def complete(mesh):
    tickets = [parked_ticket(mesh, branch) for branch in (EXACT, EXCHANGE)]
    # The donor's response is already committed. Drop the destination warrant
    # before delivering it to the owner, then restore the row at a later cut.
    dest_warrant = [1, 13, 101]
    cut = mesh.invoke(OWNER, {"op": "growth-cut"})
    if cut["version"] == 1:
        revoked = list(cut["facts"])
        revoked.remove(dest_warrant)
        cut = mesh.invoke(OWNER, {"op": "growth-cut", "version": 1, "facts": revoked})
    if cut["version"] not in (2, 3):
        raise ValueError(f"growth example cannot resume from cut {cut['version']}")
    refused = mesh.receive_callback(tickets[0])
    if refused.get("status") != "refused":
        raise ValueError(f"revoked destination warrant did not block execution: {refused}")
    if cut["version"] == 2:
        mesh.invoke(OWNER, {"op": "growth-cut", "version": 2, "facts": [*cut["facts"], dest_warrant]})
    exact = mesh.advance(OWNER, EXACT)
    exchanged = mesh.receive_callback(tickets[1])
    if any(result.get("status") != "returned" for result in (exact, exchanged)):
        raise ValueError(f"restored cut did not admit both continuations: {exact}, {exchanged}")
    observed = [(r["clock_code"], r["value"]) for r in (exact, exchanged)]
    if observed != [(5, 15), (6, 16)]:
        raise ValueError(f"unexpected callback clock observations: {observed}")

    # Redelivery retrieves the decision made at the time of that delivery. A
    # separate owner turn executed the retained callback after restoration.
    repeats = [mesh.receive_callback(ticket) for ticket in tickets]
    if [(r["status"], r["duplicate"]) for r in repeats] != [("refused", True), ("returned", True)]:
        raise ValueError(f"delivery history changed on replay: {repeats}")
    for branch in (EXACT, EXCHANGE):
        mesh.advance(OWNER, branch)
        state = mesh.invoke(OWNER, {"op": "inspect", "branch": branch})
        if sum(event["op"] == "growth-return" for event in state["events"]) != 1:
            raise ValueError(f"expected one return in branch {branch}")
    old = mesh.invoke(OWNER, {"op": "inspect", "branch": ARCHIVED})["completed"]
    inherited = mesh.advance(OWNER, INHERITED)
    missing = mesh.advance(OWNER, UNROUTED)
    return {"archived": old, "inherited": inherited, "unrouted": missing,
            "revoked": refused, "restored": [exact, exchanged],
            "replayed_deliveries": [r["status"] for r in repeats]}


def capture(directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{world}.sqlite").exists() for world in (OWNER, DONOR)):
        raise ValueError("growth example needs fresh journals for both vats")
    with Mesh(members(directory)) as mesh:
        return park(mesh)


def resume(directory):
    directory = Path(directory)
    if not all((directory / f"{world}.sqlite").is_file() for world in (OWNER, DONOR)):
        raise ValueError("expected a captured pair of vat journals")
    with Mesh(members(directory)) as mesh:
        return complete(mesh)


def run(directory):
    capture(directory)
    return resume(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--directory", type=Path, help="retain the two vat journals in a fresh directory")
    mode.add_argument("--capture", type=Path, help="park both requests with replies in the donor's journal")
    mode.add_argument("--resume", type=Path, help="reopen a captured pair of vats")
    args = parser.parse_args()
    if args.capture is not None:
        result = {"tickets": capture(args.capture)}
    elif args.resume is not None:
        result = resume(args.resume)
    elif args.directory is None:
        with TemporaryDirectory() as directory:
            result = run(directory)
    else:
        result = run(args.directory)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
