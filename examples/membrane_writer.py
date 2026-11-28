"""Hand a dock's cargo-order proposal between two crews, then commit it at the dock."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh


DOCK, PILOT, YARD = 1, 2, 3
ORIGIN = (DOCK, 10, 100)   # world, emitting branch, published source
BRIDGE = (PILOT, 20, 201)  # world, receiving branch, sealed proposal
GANTRY = (YARD, 20, 301)
SPARE = (PILOT, 21, 202)
WORLDS = (DOCK, PILOT, YARD)
BAY, LOAD_CHANNEL, LOAD_ROOT, TONNES = 7, 40, 310, 72


def holder(proposal, generation):
    return dict(world=proposal[0], branch=proposal[1], generation=generation)


def prepare(mesh):
    # The program cites the yard's load reading in its proposed update.
    # A carried copy can evaluate this same program at either crew.
    read = dict(world=YARD, root=LOAD_ROOT, method=1, arg=BAY)
    order = [{"ask": read}, {"put": dict(key=BAY, version=0, value={"field": [0, "answer"]}, cite=[0])}]
    emit = dict(program=order, bind={}, cite=[], membrane=[{"live": dict(world=YARD, channel=LOAD_CHANNEL)}])
    mesh.invoke(YARD, dict(op="publish", root=LOAD_ROOT, entries=[[1, BAY, TONNES]]))
    mesh.invoke(YARD, dict(op="publish-channel", channel=LOAD_CHANNEL, expected=0, root=LOAD_ROOT))
    mesh.invoke(DOCK, dict(op="start", branch=ORIGIN[1], program=[{"emit": emit}]))
    mesh.advance(DOCK, ORIGIN[1])
    mesh.invoke(DOCK, dict(op="grant", branch=ORIGIN[1], key=BAY))
    mesh.invoke(DOCK, dict(op="publish-membrane", branch=ORIGIN[1], root=ORIGIN[2]))
    writer = dict(world=PILOT, branch=BRIDGE[1])
    opening = expect(mesh.invoke(DOCK, dict(op="open-membrane-return", branch=ORIGIN[1], root=ORIGIN[2],
                                         key=BAY, writer=writer)), "opened", writer=holder(BRIDGE, 0))
    mesh.open_membrane(*ORIGIN, *BRIDGE[:2])
    ready = expect(mesh.poll_membrane(*BRIDGE[:2], 0), "ready", value=TONNES)
    mesh.carry_membrane(*BRIDGE, *GANTRY[:2])
    mesh.carry_membrane(*GANTRY, *SPARE[:2])
    return opening, ready["observations"][0]


def delegate(mesh, source, target, generation):
    return mesh.delegate_membrane_return(*source, *ORIGIN, *target[:2], generation=generation)


def settle(mesh, proposal, generation):
    return mesh.return_membrane(*proposal, *ORIGIN, generation=generation)


def run(directory):
    with Mesh(members(directory, WORLDS)) as mesh:
        opening, row = prepare(mesh)
        missing = expect(mesh.return_membrane(*BRIDGE, *ORIGIN), "refused", reason="writer-required")
        copy = expect(settle(mesh, SPARE, 0), "refused", reason="writer")
        away = expect(delegate(mesh, BRIDGE, GANTRY, 0), "delegated", writer=holder(GANTRY, 1),
                      duplicate=False)
        expect(settle(mesh, BRIDGE, 1), "refused", reason="writer")

    # Every member reopens its own SQLite journal. The gantry can delegate
    # back to the bridge even though both branches have the same local number.
    with Mesh(members(directory, WORLDS)) as mesh:
        home = expect(delegate(mesh, GANTRY, BRIDGE, 1), "delegated", writer=holder(BRIDGE, 2),
                      duplicate=False)
        recovery = expect(delegate(mesh, BRIDGE, GANTRY, 0), "delegated", writer=away["writer"],
                          duplicate=True)
        delayed = expect(settle(mesh, BRIDGE, 0), "refused", reason="stale-writer")
        if mesh.invoke(DOCK, dict(op="target", key=BAY)) is not None:
            raise ValueError("a delayed cargo order changed the dock's bay")

        # This is the original immutable proposal, now explicitly enacted at
        # generation 2. Reusing its generation-0 request was refused above.
        accepted = expect(settle(mesh, BRIDGE, 2), "committed", duplicate=False)
        head = accepted["target"]
        if (head["version"], head["value"], head["citations"]) != (1, TONNES, [row]):
            raise ValueError("the dock committed another order or observation")
        mesh.invoke(DOCK, dict(op="revoke", branch=ORIGIN[1], key=BAY))

    with Mesh(members(directory, (DOCK, PILOT))) as mesh:
        replay = expect(settle(mesh, BRIDGE, 2), "committed", duplicate=True)
        old = expect(settle(mesh, BRIDGE, 0), "conflict", reason="already-committed")
        if replay["target"] != head or mesh.invoke(DOCK, dict(op="target", key=BAY)) != head:
            raise ValueError("recovery of the committed order advanced the shared target")
    return dict(writers=[opening["writer"], away["writer"], home["writer"]],
                missing_writer=missing["reason"], copied_branch=copy["reason"], delayed_order=delayed["reason"],
                recovered_transfer=recovery["writer"], target=head, replay_after_revoke=replay["duplicate"],
                old_order_after_commit=old["reason"])


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
