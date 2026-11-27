"""Change a release builder's observer while the builder is waiting on another world."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from runtime.mesh import Mesh, local_member


WORLD, REVIEW, CLOCK = 10, 20, 30
GROUP, HISTORY, EXTENDED = 7, 100, 101
# The two toolchain roots report the same compatibility code for the same image.
# A statement rooted at the first cannot attest anything at the second.
STABLE = [REVIEW, 81, 6, 41, 37]
PORTABLE = [REVIEW, 82, 6, 41, 37]
CALENDAR = [CLOCK, 33, 2, 10, 1]
RELEASE_SIGNAL = [REVIEW, 84, 9, 0, 111]


def members_at(directory):
    return {w: local_member(w, Path(directory) / f"{w}.sqlite") for w in (WORLD, REVIEW, CLOCK)}


def at(mesh, op, **fields):
    return mesh.invoke(WORLD, {"op": op, **fields})


def ask(demand):
    world, root, method, arg, _ = demand
    return {"ask": dict(world=world, root=root, method=method, arg=arg)}


def release_events(include_portable):
    # The package for the original target depends on its own platform's report.
    # The independent portability report can arrive later without changing that past.
    events = [
        dict(id=10, time=0, site=0, group=0, demand=RELEASE_SIGNAL),
        dict(id=11, time=1, site=1, group=GROUP, demand=STABLE),
        dict(id=13, time=4, site=0, group=0, demand=RELEASE_SIGNAL),
    ]
    edges = [[10, 11], [11, 13]]
    if include_portable:
        events.append(dict(id=12, time=3, site=2, group=GROUP, demand=PORTABLE))
        edges.append([10, 12])
    return {"events": events, "edges": edges}


def prepare(mesh, pending_birth=False):
    for world, root, method, arg, answer in [STABLE, PORTABLE, CALENDAR, RELEASE_SIGNAL]:
        mesh.invoke(world, {"op": "publish", "root": root, "entries": [[method, arg, answer]]})
    at(mesh, "publish-history", root=HISTORY, **release_events(not pending_birth))


def publish_extension(mesh):
    at(mesh, "publish-history", root=EXTENDED, parent=HISTORY, **release_events(True))


def start_builder(mesh, branch, key, quantifier="all"):
    program = [
        ask(STABLE),
        {"stage": dict(history=HISTORY, level=1, group=GROUP, quantifier=quantifier,
                       key=key, value=2027, cite=[0])},
        ask(RELEASE_SIGNAL),
        {"regraft": {}},
    ]
    at(mesh, "start", branch=branch, program=program)
    at(mesh, "grant", branch=branch, key=key)
    mesh.advance(WORLD, branch)
    historical = mesh.advance(WORLD, branch)["historical"]
    question = at(mesh, "tick", branch=branch)["question"]
    return historical, question


def new_clock():
    # Same old rank everywhere except site 2, where the agreed calendar supplies it.
    return {"if": [{"eq": [{"event": "site"}, 2]}, {"field": [0, "answer"]}, {"event": "previous"}]}


def change(mesh, target, branch, rank, *, authorize=True, **options):
    at(mesh, "start", branch=branch, program=[
        ask(CALENDAR),
        {"refoliate": {"target": target, "level": 1, "rank": rank, "cite": [0], **options}},
    ])
    if authorize:
        at(mesh, "allow-observer", branch=target, editor=branch)
    mesh.advance(WORLD, branch)
    return mesh.advance(WORLD, branch)["current"]


def publish_clock(mesh, branch, **options):
    # The producer binds its calendar reading. The recipient later supplies
    # which live observer may be changed and exercises its local permission.
    template = [{"refoliate": {
        "target": {"param": "recipient"}, "level": 1, "rank": {
            "if": [{"eq": [{"event": "site"}, 2]}, {"param": "meeting"}, {"event": "previous"}]
        }, "cite": [], **options,
    }}]
    mesh.invoke(CLOCK, {"op": "start", "branch": branch, "program": [
        ask(CALENDAR), {"emit": {"program": template, "bind": {"meeting": {"field": [0, "answer"]}},
                                "cite": [0]}},
    ]})
    mesh.advance(CLOCK, branch)
    return mesh.advance(CLOCK, branch)


def write_repair_request(mesh, branch, destination):
    """Export the live target, admitted statements, and residual from one snapshot."""
    state = at(mesh, "inspect", branch=branch)
    current = state["proposal"]["current"]
    request = {
        "targets": current["demands"],
        "statements": state["rows"] + state.get("evidence", []),
        "missing": [list(key) for key in dict.fromkeys(map(tuple, current["missing"]))],
    }
    destination.write_text(json.dumps(request, indent=2) + "\n", encoding="utf-8")


def show(directory, repair_request=None):
    with Mesh(members_at(directory)) as mesh:
        prepare(mesh, pending_birth=True)
        old, _ = start_builder(mesh, branch=1, key=50)
        start_builder(mesh, branch=2, key=51, quantifier="any")
        publish_extension(mesh)
        new = change(mesh, 1, 101, new_clock(), history=EXTENDED)
        if repair_request is not None:
            write_repair_request(mesh, 1, repair_request)
        emission = publish_clock(mesh, 70, history=EXTENDED)
        at(mesh, "plant", branch=102, form=emission["form"])
        at(mesh, "fill", branch=102, bindings={"recipient": 2})
        at(mesh, "allow-observer", branch=2, editor=102)
        some = mesh.advance(WORLD, 102)["current"]
        print(f"Platform report 12 was added while both builders waited. "
              f"Reports at cutoff 1: {old['members']} under the captured clock, "
              f"{new['members']} under the calendar resident's clock.")
        print(f"Captured universal still has its pinned witness. Live universal needs {new['missing']}.")
        print(f"The scheduler emitted the clock as source. Its recipient filled the observer and "
              f"ran that program. The live existential still has witness {some['covered']}.")

        mesh.advance(WORLD, 2)  # Deliver the separate pending ordinary question.
        committed = mesh.advance(WORLD, 2)
        print(f"Existential branch committed target {committed['target']['key']}.")
        mesh.advance(WORLD, 1)
        needed = mesh.advance(WORLD, 1)
        for demand in needed["missing"]:
            at(mesh, "request-evidence", branch=1, demand=demand)
            mesh.advance(WORLD, 1)
        at(mesh, "revoke", branch=1, key=50)
        at(mesh, "grant", branch=1, key=50)
        refused = mesh.advance(WORLD, 1)
        print(f"After filling both roots and rotating the write grant: {refused['reason']}. "
              f"Target 50 is {at(mesh, 'target', key=50)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repair-request", type=Path, metavar="PATH",
                        help="save the waiting builder's live proof request for candle/repair.py")
    args = parser.parse_args()
    with TemporaryDirectory() as path:
        show(Path(path), args.repair_request)
