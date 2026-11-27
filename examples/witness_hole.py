"""Choose a release image for platforms that now share one deployment decision."""

import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from runtime.mesh import Mesh, local_member


RELEASE, REGISTRY = 10, 20
BUILDER, KEY, GROUP = 1, 50, 7
HISTORY, IMAGE_CATALOG = 100, 81
ABI = [REGISTRY, 80, 6, 41, 1]
PLATFORM_IMAGES = {
    11: [11, 17, 23],
    12: [13, 17, 23],
    13: [19, 23],
}


def members_at(directory):
    directory = Path(directory)
    return {w: local_member(w, directory / f"{w}.sqlite") for w in (RELEASE, REGISTRY)}


def start_release(mesh, branch=BUILDER, key=KEY):
    # The shared ABI receipt proves every ordinary stage demand. Each
    # platform also publishes the image IDs its loader can actually boot.
    producer, root, method, arg, answer = ABI
    mesh.invoke(producer, {"op": "publish", "root": root, "entries": [[method, arg, answer]]})
    mesh.invoke(REGISTRY, {"op": "publish-witnesses", "root": IMAGE_CATALOG,
                           "candidates": [17, 23]})
    events = [dict(id=0, time=0, site=0, group=0, demand=ABI)]
    for rank, (platform, images) in enumerate(PLATFORM_IMAGES.items(), 1):
        events.append(dict(id=platform, time=rank, site=platform, group=GROUP,
                           demand=ABI, accepts=images))
    mesh.invoke(RELEASE, {"op": "publish-history", "root": HISTORY, "events": events,
                          "edges": [[0, platform] for platform in PLATFORM_IMAGES]})
    program = [
        {"ask": {"world": producer, "root": root, "method": method, "arg": arg}},
        {"stage": {"history": HISTORY, "group": GROUP, "level": 3,
                   "quantifier": "all", "key": key, "value": 0, "cite": [0]}},
        {"await-common": {"world": REGISTRY, "root": IMAGE_CATALOG, "anchor": 11, "cite": []}},
        {"regraft": {"value": {"witness": 0}}},
    ]
    mesh.invoke(RELEASE, {"op": "start", "branch": branch, "program": program})
    mesh.invoke(RELEASE, {"op": "grant", "branch": branch, "key": key})
    mesh.advance(RELEASE, branch)
    return mesh.advance(RELEASE, branch)["historical"]


def merge_platforms(mesh, editor, platforms, branch=BUILDER):
    # All three platforms remain in the cut at level 3. A clock resident
    # moves the chosen platforms onto the anchor's leaf at time 1.
    rank = {"event": "time"}
    for platform in reversed(platforms):
        rank = {"if": [{"eq": [{"event": "id"}, platform]}, 1, rank]}
    program = [{"refoliate": {"target": branch, "level": 3, "rank": rank, "cite": []}}]
    try:
        mesh.invoke(RELEASE, {"op": "start", "branch": editor, "program": program})
    except ValueError as exc:
        if str(exc) != "branch id in use":
            raise
        existing = mesh.invoke(RELEASE, {"op": "inspect", "branch": editor})
        if program != existing["program"]:
            raise ValueError(f"clock branch {editor} has different source") from exc
        if existing["pc"] == len(program):
            builder = mesh.invoke(RELEASE, {"op": "inspect", "branch": branch})
            return next(e["current"] for e in builder["events"] if e.get("actor") == editor
                        and e["op"] == "view")
    mesh.invoke(RELEASE, {"op": "allow-observer", "branch": branch, "editor": editor})
    return mesh.advance(RELEASE, editor)["current"]


def deployment_class(view):
    ranks = dict(view["ranks"])
    return [platform for platform in view["members"] if ranks[platform] == ranks[11]]


def capture(directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    ticket_file = directory / "ticket.json"
    if (directory / f"{REGISTRY}.sqlite").exists() or ticket_file.exists():
        raise ValueError("capture requires a fresh directory for these journals")
    # Reserve the owner's new database before starting either process.
    (directory / f"{RELEASE}.sqlite").touch(exist_ok=False)
    with Mesh(members_at(directory)) as mesh:
        start_release(mesh)
        merge_platforms(mesh, 40, [11, 12])
        ticket = mesh.send_witness(RELEASE, BUILDER)
    # Both databases are closed. Publish the ticket last, so a partial
    # capture cannot be mistaken for a ready one.
    with TemporaryDirectory(dir=directory) as staging:
        temp = Path(staging) / "ticket"
        with temp.open("w", encoding="utf-8") as out:
            json.dump(ticket, out, indent=2)
            out.write("\n")
            out.flush()
            os.fsync(out.fileno())
        os.link(temp, ticket_file)
    return ticket


def resume(directory):
    directory = Path(directory)
    paths = [directory / name for name in (f"{RELEASE}.sqlite", f"{REGISTRY}.sqlite", "ticket.json")]
    if not all(path.is_file() for path in paths):
        raise ValueError("incomplete screenshot; both SQLite journals and ticket.json are required")
    ticket = json.loads(paths[2].read_text(encoding="utf-8"))
    with Mesh(members_at(directory)) as mesh:
        inspect = {"op": "inspect", "branch": BUILDER}
        state = mesh.invoke(RELEASE, inspect)
        tickets = [{key: e["question"][key] for key in ("caller", "branch", "slot", "world")}
                   for e in state["events"] if e["op"] == "ask-witness"]
        if not tickets or ticket != tickets[0]:
            raise ValueError("saved ticket differs from the release's original witness request")
        outcome = state["proposal"].get("outcome")
        already_settled = outcome is not None
        if outcome is None:
            merge_platforms(mesh, 41, [11, 12, 13])
            # Redelivery returns the owner's receipt if an earlier resume
            # already reached this point and lost its response.
            mesh.receive_witness(ticket)
            while True:
                step = mesh.advance(RELEASE, BUILDER)
                if step["op"] == "witness-filled":
                    continue
                if step["op"] != "regraft":
                    raise ValueError(f"release stopped at {step['op']} ({step.get('reason', '')})")
                break
            state = mesh.invoke(RELEASE, inspect)
            outcome = state["proposal"]["outcome"]
        if outcome["op"] != "regraft":
            raise ValueError(f"release already settled with {outcome.get('reason', outcome['op'])}")
        proposal = state["proposal"]
        first = next(e["current"] for e in state["events"] if e.get("actor") == 40
                     and e["op"] == "view")
        reply = next(e for e in state["events"] if e["op"] in ("witness-stale", "witness-filled")
                     and e["question"]["slot"] == ticket["slot"])
        return dict(cut=proposal["historical"]["members"], original=deployment_class(proposal["historical"]),
                    requested=deployment_class(first), current=deployment_class(proposal["current"]),
                    late=reply["op"], previous_image=reply["witness_value"],
                    witness=state["holes"][0]["fill"]["witness"], installed=outcome["target"]["value"],
                    already_settled=already_settled)


def run(directory):
    capture(directory)
    return resume(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--directory", type=Path, help="run and retain the journals in a fresh directory")
    mode.add_argument("--capture", type=Path, help="park the two journals with their first proof in flight")
    mode.add_argument("--resume", type=Path, help="reopen a parked screenshot and complete its release")
    args = parser.parse_args()
    try:
        if args.capture is not None:
            ticket = capture(args.capture)
            print(f"Captured Release waiting on Registry's witness reply in slot {ticket['slot']}. "
                  f"Reopen {args.capture} with --resume.")
            return
        if args.resume is not None:
            report = resume(args.resume)
        elif args.directory is not None:
            report = run(args.directory)
        else:
            with TemporaryDirectory() as directory:
                report = run(directory)
    except (ValueError, OSError) as error:
        parser.exit(1, f"Release image: {error}\n")
    if report["already_settled"]:
        print("This release already committed. Reopened its saved decision.")
    print(f"Visible platforms at cutoff 3: {report['cut']}.")
    print(f"Platform 11's deployment class changed from {report['original']} "
          f"to {report['requested']}. Registry proved image {report['previous_image']} "
          "would boot on both platforms.")
    print(f"Both vats restarted. The class became {report['current']}. "
          f"Delivery of the old proof returned {report['late']}.")
    print(f"Registry supplied image {report['witness']} with a fresh proof. "
          f"The release continuation installed image {report['installed']}.")


if __name__ == "__main__":
    main()
