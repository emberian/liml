"""Carry one platform image proof through a new clock and two genuine history births."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.witness_hole import ABI, BUILDER, GROUP, HISTORY, IMAGE_CATALOG, KEY, REGISTRY, RELEASE, members_at
from runtime.mesh import Mesh


CANDIDATE = 23
MAKER = 35
# Catalog order deliberately puts an admissible alternative first for platform 13.
# The residual question must bind the candidate that the screenshot already carries.
PLATFORMS = ((11, [11, 23]), (12, [13, 23]), (13, [19, 23]), (14, [23, 29]))


def state(mesh):
    return mesh.invoke(RELEASE, {"op": "inspect", "branch": BUILDER})


def fill(mesh):
    return state(mesh)["holes"][0]["fill"]


def _publish(mesh, history):
    count = 2 + history - HISTORY
    events = [dict(id=0, time=0, site=0, group=0, demand=ABI)]
    edges = []
    for platform, images in PLATFORMS[:count]:
        events.append(dict(id=platform, time=1, site=platform, group=GROUP,
                           demand=ABI, accepts=images))
        edges.append([0, platform])
    request = dict(op="publish-history", root=history, events=events, edges=edges)
    if history > HISTORY:
        request["parent"] = history - 1
    return mesh.invoke(RELEASE, request)


def extend(mesh, history):
    """Add one platform under the immutable preceding history root. Safe to retry."""
    if history not in (HISTORY + 1, HISTORY + 2):
        raise ValueError("extension must name a release history of 101 or 102")
    return _publish(mesh, history)


def prepare(mesh, resident_itinerary=()):
    """Start from empty journals and stop just after the first Candle-checked fill."""
    producer, root, method, arg, answer = ABI
    mesh.invoke(producer, dict(op="publish", root=root, entries=[[method, arg, answer]]))
    mesh.invoke(REGISTRY, dict(op="publish-witnesses", root=IMAGE_CATALOG, candidates=[19, CANDIDATE]))
    _publish(mesh, HISTORY)
    # Look up the same event when its current contract accepts this candidate.
    # Only an archived proof can satisfy that lookup. Births become holes.
    transport = {"if": [{"case": "accepts"}, {"add": [{"param": "offset"}, {"case": "id"}]}, 0]}
    program = [
        {"ask": dict(world=producer, root=root, method=method, arg=arg)},
        {"stage": dict(history=HISTORY, group=GROUP, level=1, quantifier="all",
                       key={"param": "key"}, value=0, cite=[0])},
        {"await-common": dict(world=REGISTRY, root=IMAGE_CATALOG, anchor=11, cite=[],
                              transport=transport)},
    ]
    for history in resident_itinerary:
        # A different chosen image can place the group on a different leaf.
        # Reading the witness makes each next observation depend on the receipt
        # at the preceding cut. The ordinary scheduler checks that dependency.
        leaf = {"if": [{"eq": [{"witness": 0}, CANDIDATE]}, 2, 3]}
        rank = {"if": [{"eq": [{"event": "group"}, GROUP]}, leaf, 0]}
        program.append({"refoliate": dict(target=BUILDER, history=history,
                                          level=3, rank=rank, cite=[])})
    program.append({"regraft": {"value": {"witness": 0}}})
    # Registry specializes a reusable proof transport from its published ABI
    # reading. Release chooses the protected key and supplies local authority.
    maker = [{"ask": dict(world=producer, root=root, method=method, arg=arg)},
             {"emit": dict(program=program, bind={"offset": {"field": [0, "answer"]}}, cite=[0])}]
    mesh.invoke(REGISTRY, dict(op="start", branch=MAKER, program=maker))
    mesh.advance(REGISTRY, MAKER)
    emitted = mesh.advance(REGISTRY, MAKER)
    mesh.invoke(RELEASE, dict(op="plant", branch=BUILDER, form=emitted["form"]))
    mesh.invoke(RELEASE, dict(op="fill", branch=BUILDER, bindings={"key": KEY}))
    mesh.invoke(RELEASE, dict(op="grant", branch=BUILDER, key=KEY))
    mesh.advance(RELEASE, BUILDER)
    mesh.advance(RELEASE, BUILDER)
    result = mesh.advance(RELEASE, BUILDER)
    if (result["op"], result.get("witness")) != ("witness-filled", CANDIDATE):
        raise ValueError(f"initial release witness was unavailable: {result}")
    return fill(mesh)


def refoliate(mesh, editor, history, clock=2, cases=None):
    """Run an authorized clock resident against the release. Safe to retry by editor."""
    if type(clock) is not int or clock < 1:
        raise ValueError("platforms must follow the rank-zero root")
    rank = clock
    if cases is not None:
        rank = clock + 1
        for platform in reversed(sorted(set(cases))):
            rank = {"if": [{"eq": [{"event": "id"}, platform]}, clock, rank]}
    rank = {"if": [{"eq": [{"event": "group"}, GROUP]}, rank, 0]}
    program = [{"refoliate": dict(target=BUILDER, history=history, level=clock + 1, rank=rank,
                                  cite=[])}]
    try:
        mesh.invoke(RELEASE, dict(op="start", branch=editor, program=program))
    except ValueError as exc:
        if str(exc) != "branch id in use":
            raise
        existing = mesh.invoke(RELEASE, dict(op="inspect", branch=editor))
        if existing["program"] != program:
            raise ValueError(f"clock branch {editor} already has different source") from exc
        if existing["pc"] == len(program):
            return next(event["current"] for event in state(mesh)["events"]
                        if event["op"] == "view" and event.get("actor") == editor)
    mesh.invoke(RELEASE, dict(op="allow-observer", branch=BUILDER, editor=editor))
    return mesh.advance(RELEASE, editor)["current"]


def run(directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    members = members_at(directory)
    if any((directory / f"{world}.sqlite").exists() for world in members):
        raise ValueError("transport demo needs a fresh directory for both journals")
    with Mesh(members) as mesh:
        original = prepare(mesh, resident_itinerary=(HISTORY, HISTORY + 1, HISTORY + 2))

    # Rehydrate the screenshot with the provider physically absent from the mesh.
    # Any attempted witness call at this clock change would fail routing.
    with Mesh({RELEASE: members[RELEASE]}) as owner:
        owner.advance(RELEASE, BUILDER)  # The planted resident changes its own clock.
        clock_step = owner.advance(RELEASE, BUILDER)
        if clock_step["op"] != "witness-transported":
            raise ValueError(f"clock change did not carry its proof: {clock_step}")
        clock_fill = fill(owner)

    growth = []
    for index in (1, 2):
        with Mesh(members) as mesh:
            current_history = HISTORY + index
            extend(mesh, current_history)
            mesh.advance(RELEASE, BUILDER)  # Its next clock targets the newly sealed history.
            ticket = mesh.send_witness(RELEASE, BUILDER)
            question = state(mesh)["witness_pending"]["question"]
        # The owner and provider may both stop after issuing the residual.
        with Mesh(members) as mesh:
            delivered = mesh.receive_witness(ticket)
            if delivered["op"] != "witness-filled":
                raise ValueError(f"growth did not fill the guarded hole: {delivered}")
            current = fill(mesh)
            growth.append(dict(history=current_history, candidate=question["candidate"],
                               requested=[r[0] for r in question["claim"]["cases"]],
                               **current["transport"], theorem=current["event_sha256"]))
    with Mesh({RELEASE: members[RELEASE]}) as owner:
        commit = owner.advance(RELEASE, BUILDER)
        if commit["op"] != "regraft":
            raise ValueError(f"release could not commit: {commit}")
    return dict(original=original["event_sha256"], clock={**clock_fill["transport"],
                "theorem": clock_fill["event_sha256"]}, growth=growth, target=commit["target"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, help="keep both SQLite journals in a fresh directory")
    args = parser.parse_args()
    if args.directory is None:
        with TemporaryDirectory() as directory:
            report = run(directory)
    else:
        report = run(args.directory)
    print(json.dumps(report, indent=2))
