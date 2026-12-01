"""Reopen an emitted sensor instrument, follow its live rows, and return a cited update."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.capsule_handoff import expect, members
from examples.resident_query import field
from examples.revise_instrument import ask
from runtime import json_words
from runtime.mesh import Mesh


OWNER, SCREEN, LAB = 1, 2, 3
EMITTER, BRANCH, COPY, REOPEN, SIBLING, STALE = 80, 81, 82, 83, 84, 85
SOURCE_ROOT, FRESH_ROOT, COMPETING_ROOT = 180, 181, 182
SEED_ROOT, SEED_METHOD, SEED_ARG, KEY = 170, 3, 9, 17
SELECT, LENS = 51, 52
SELECT_METHOD, LENS_METHOD = 4, 5
SELECT_FIRST, SELECT_SECOND = 201, 202
LENS_FIRST, LENS_SECOND, LENS_EMPTY, LENS_LAST = 211, 212, 213, 214


def emitter():
    program = [
        ask({"param": "site"}, {"param": "seed"}, SEED_METHOD, {"param": "arg"}),
        ask(LAB, SELECT_FIRST, SELECT_METHOD, field(0, "answer")),
        ask(LAB, LENS_FIRST, LENS_METHOD, field(1, "answer")),
        {"put": {"key": field(0, "answer"), "version": 0, "value": field(2, "answer"), "cite": [0, 1, 2]}},
    ]
    return [ask(LAB, SEED_ROOT, SEED_METHOD, SEED_ARG), {"emit": {
        "program": program, "bind": {"site": field(0, "world"), "seed": field(0, "root"), "arg": field(0, "arg")},
        "cite": [0], "membrane": [{"freeze": 0},
            {"live": {"world": field(0, "world"), "channel": SELECT}}, {"hole": "lens"}],
    }}]


def publish(mesh, channel, expected, root, entries):
    mesh.invoke(LAB, {"op": "publish", "root": root, "entries": entries})
    return expect(mesh.invoke(LAB, {"op": "publish-channel", "channel": channel, "expected": expected, "root": root}),
                  "published", generation=expected + 1)


def view(mesh, branch=BRANCH, world=SCREEN):
    return mesh.invoke(world, {"op": "membrane-view", "branch": branch})


def bind_lens(mesh, branch=BRANCH, world=SCREEN):
    current = view(mesh, branch, world)
    return mesh.invoke(world, {"op": "edit-membrane", "branch": branch, "revision": current["revision"],
                               "index": 2, "binding": {"live": {"world": LAB, "channel": LENS}}})


def stage(mesh, root):
    mesh.invoke(OWNER, {"op": "publish-membrane", "branch": EMITTER, "root": root})
    return expect(mesh.invoke(OWNER, {"op": "open-membrane-return", "branch": EMITTER, "root": root, "key": KEY}),
                  "opened")


def prepare(directory):
    directory.mkdir(parents=True, exist_ok=True)
    worlds = (OWNER, SCREEN, LAB)
    if any((directory / f"{world}.sqlite").exists() for world in worlds):
        raise ValueError("prepare needs fresh vat journals")
    with Mesh(members(directory, worlds)) as mesh:
        mesh.invoke(LAB, {"op": "publish", "root": SEED_ROOT, "entries": [[SEED_METHOD, SEED_ARG, KEY]]})
        publish(mesh, SELECT, 0, SELECT_FIRST, [[SELECT_METHOD, KEY, 40]])
        publish(mesh, LENS, 0, LENS_FIRST, [[LENS_METHOD, 40, 90]])
        mesh.invoke(OWNER, {"op": "start", "branch": EMITTER, "program": emitter()})
        frozen = mesh.advance(OWNER, EMITTER)["statement"]
        released = mesh.advance(OWNER, EMITTER)
        if released["op"] != "emit" or released["citations"] != [frozen]:
            raise ValueError("the publisher did not emit from its own issued observation")
        mesh.invoke(OWNER, {"op": "grant", "branch": EMITTER, "key": KEY})
        stage(mesh, SOURCE_ROOT)
        mesh.open_membrane(OWNER, EMITTER, SOURCE_ROOT, SCREEN, BRANCH)
        expect(view(mesh), "awaiting-channel", observations=[frozen, None, None])
    return frozen


def capture(directory):
    frozen = prepare(directory)
    with Mesh(members(directory, (SCREEN, LAB))) as mesh:
        expect(mesh.poll_membrane(SCREEN, BRANCH, 1), "hole")
        bind_lens(mesh)
        first = expect(mesh.poll_membrane(SCREEN, BRANCH, 2), "ready", key=KEY, value=90)
        publish(mesh, SELECT, 1, SELECT_SECOND, [[SELECT_METHOD, KEY, 41]])
        redirected = expect(mesh.poll_membrane(SCREEN, BRANCH, 1), "awaiting-channel")
        if redirected["observations"][2] is not None or redirected["observations"][1][-1] != 41:
            raise ValueError("the dependent question retained an answer to its previous argument")
        expect(mesh.poll_membrane(SCREEN, BRANCH, 2), "absent")
        publish(mesh, LENS, 1, LENS_SECOND, [[LENS_METHOD, 41, 100]])
        expect(mesh.poll_membrane(SCREEN, BRANCH, 2), "ready", value=100)
        publish(mesh, LENS, 2, LENS_EMPTY, [])
        removed = expect(mesh.poll_membrane(SCREEN, BRANCH, 2), "absent")
        if removed["observations"][2] is not None:
            raise ValueError("a removed lens row survived its publication")
        publish(mesh, LENS, 3, LENS_LAST, [[LENS_METHOD, 41, 110]])
        final = expect(mesh.poll_membrane(SCREEN, BRANCH, 2), "ready", value=110)
        if final["observations"][0] != frozen or final["observations"][2][3:] != [LAB, LENS_LAST, LENS_METHOD, 41, 110]:
            raise ValueError("the reopened instrument lost its frozen row or its live input address")
        try:
            mesh.invoke(SCREEN, {"op": "edit-membrane", "branch": BRANCH, "revision": first["revision"],
                                "index": 2, "binding": {"hole": "old-lens"}})
        except ValueError as error:
            if "different revision" not in str(error):
                raise
        else:
            raise ValueError("an edit to the old lens displaced the current address")
        mesh.carry_membrane(SCREEN, BRANCH, 220, LAB, COPY)
        sibling = expect(view(mesh, COPY, LAB), "ready", value=110)
        if sibling["observations"] != final["observations"]:
            raise ValueError("the copied ready image changed its observations")
    return {"frozen": frozen, "old_read": {"address": first["observations"][2][3:7], "value": first["value"]},
            "new_read": {"address": final["observations"][2][3:7], "value": final["value"]},
            "removed": removed["status"]}


def resume(directory):
    if not (directory / f"{OWNER}.sqlite").is_file():
        raise ValueError("resume needs the original member journals")
    with Mesh(members(directory, (OWNER, SCREEN))) as mesh:
        mesh.invoke(OWNER, {"op": "revoke", "branch": EMITTER, "key": KEY})
        refused = expect(mesh.return_membrane(SCREEN, BRANCH, 220, OWNER, EMITTER, SOURCE_ROOT),
                         "refused", reason="revoked")
        mesh.invoke(OWNER, {"op": "grant", "branch": EMITTER, "key": KEY})
        expect(mesh.return_membrane(SCREEN, BRANCH, 220, OWNER, EMITTER, SOURCE_ROOT), "refused", reason="revoked")
        stage(mesh, FRESH_ROOT)
        stage(mesh, COMPETING_ROOT)
        mesh.open_membrane(OWNER, EMITTER, FRESH_ROOT, SCREEN, REOPEN)
        mesh.open_membrane(OWNER, EMITTER, COMPETING_ROOT, SCREEN, STALE)

    # A fresh authority epoch needs a fresh source opening. Replay the two
    # selector generations, then the four lens generations at the final address.
    with Mesh(members(directory, (SCREEN, LAB))) as mesh:
        for _ in (SELECT_FIRST, SELECT_SECOND):
            mesh.poll_membrane(SCREEN, REOPEN, 1)
        bind_lens(mesh, REOPEN)
        for status in ("absent", "ready", "absent", "ready"):
            latest = expect(mesh.poll_membrane(SCREEN, REOPEN, 2), status)
        mesh.carry_membrane(SCREEN, REOPEN, 221, LAB, SIBLING)
        mesh.poll_membrane(SCREEN, STALE, 1)
        bind_lens(mesh, STALE)
        expect(mesh.poll_membrane(SCREEN, STALE, 2), "ready", value=90)

    with Mesh(members(directory, (OWNER, SCREEN, LAB))) as mesh:
        committed = expect(mesh.return_membrane(SCREEN, REOPEN, 221, OWNER, EMITTER, FRESH_ROOT),
                           "committed", duplicate=False)
        target = mesh.invoke(OWNER, {"op": "target", "key": KEY})
        if (target != committed["target"] or target["version"] != 1 or target["value"] != 110
                or target["citations"] != latest["observations"]):
            raise ValueError("the origin's guarded write has the wrong version, value or cited rows")
        losing = expect(mesh.return_membrane(LAB, SIBLING, 222, OWNER, EMITTER, FRESH_ROOT),
                        "conflict", reason="already-committed")
        stale = expect(mesh.return_membrane(SCREEN, STALE, 223, OWNER, EMITTER, COMPETING_ROOT),
                       "conflict", reason="version", expected=0, observed=1)
        mesh.invoke(OWNER, {"op": "revoke", "branch": EMITTER, "key": KEY})
        expect(mesh.return_membrane(SCREEN, REOPEN, 221, OWNER, EMITTER, FRESH_ROOT), "committed", duplicate=True)
    return {"old_closure": refused["reason"], "fresh_epoch": target["epoch"], "target": target,
            "competing_return": losing["reason"], "competing_source": stale["reason"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="emit the instrument and follow it through disappearance and rebirth")
    mode.add_argument("--resume", type=Path, help="reopen the saved branches and return the guarded update")
    mode.add_argument("--directory", type=Path, help="run both phases and retain the three journals")
    args = parser.parse_args()
    if args.capture:
        result = capture(args.capture)
    elif args.resume:
        result = resume(args.resume)
    elif args.directory:
        result = {"capture": capture(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            result = {"capture": capture(directory), "resume": resume(directory)}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
