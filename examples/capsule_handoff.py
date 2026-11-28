"""Transfer a suspended resident between two vats and reopen it at another cut."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from runtime.mesh import Mesh, local_member

OWNER, VISITOR = 1, 2
START, HOME, OTHER_HISTORY, INSTRUMENT = 10, 11, 12, 13
ORIGINAL, EDITED = 20, 21
PAST, IDLE, SWAP, OTHER_PAST, CALIBRATED = 101, 102, 103, 104, 105
OUTBOUND, INBOUND = 201, 202
SOURCE = ROOT / "calculus/examples/resume-capsule.json"
CALIBRATION = [{"names": [[10, 110]], "read": [[10, [[70, 0, 7, 1]]]]}]


def members(directory, worlds):
    return {world: local_member(world, directory / f"{world}.sqlite") for world in worlds}


def pin(key, world, root):
    return {"key": key, "world": world, "root": root}


def cut(mesh, world, version, pins, grants, **options):
    return mesh.invoke(world, {"op": "capsule-cut", "version": version, "facts": [],
                               "pins": pins, "grants": grants, **options})


def expect(verdict, status, **fields):
    if verdict.get("status") != status or any(verdict.get(k) != v for k, v in fields.items()):
        raise ValueError(f"expected {status} with {fields}, received {verdict}")
    return verdict


def imported(mesh, world, branch, program, past):
    image = mesh.invoke(world, {"op": "inspect", "branch": branch})
    if image["program"] != program or image["prefix"] != [past]:
        raise ValueError("import changed the sealed program or its consumed observations")
    receipt, = (offer for offer in image["evidence"] if offer["row"] == past)
    return {"origin": image["origin"], "program": image["events"][0]["registration"]["program"],
            "receipt": receipt["question"]}


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{world}.sqlite").exists() for world in (OWNER, VISITOR)):
        raise ValueError("capture needs fresh journals for both vats")
    source = load(SOURCE)
    past, idle = source["facts"]
    swap = [idle[0], idle[1], 1]
    other_past = [past[0], past[1], 0]
    with Mesh(members(directory, (OWNER, VISITOR))) as mesh:
        for issuer, root, row in ((VISITOR, PAST, past), (OWNER, IDLE, idle), (VISITOR, SWAP, swap),
                                  (VISITOR, OTHER_PAST, other_past), (VISITOR, CALIBRATED, [110, 70, 0])):
            mesh.invoke(issuer, {"op": "publish-capsule-replies", "root": root, "facts": [row]})
        cut(mesh, OWNER, 0, [pin(10, VISITOR, PAST)], [])
        cut(mesh, VISITOR, 0, [pin(10, VISITOR, PAST)], [])
        mesh.invoke(OWNER, {"op": "start-capsule", "branch": START,
                            "program": source["program"], "entry": source["entry"]})
        ticket = mesh.send_capsule_query(OWNER, START)
        expect(mesh.receive_capsule_query(ticket), "parked", key=20, prefix=[past])

        # The archived prefix contains the reply to question 10. Both foreign
        # branches read the same pinned answer to 20 after the fork.
        mesh.carry_capsule(OWNER, START, OUTBOUND, VISITOR, ORIGINAL)
        outbound = imported(mesh, VISITOR, ORIGINAL, source["program"], past)
        mesh.invoke(VISITOR, {"op": "fork", "branch": ORIGINAL, "child": EDITED,
                              "program": source["revised"]})
        expect(mesh.advance(VISITOR, EDITED, budget=0), "parked", key=20, prefix=[past])
        mesh.carry_capsule(VISITOR, EDITED, INBOUND, OWNER, HOME)
        inbound = imported(mesh, OWNER, HOME, source["revised"], past)
        if outbound["receipt"] != inbound["receipt"]:
            raise ValueError("the second handoff changed the identity of the consumed reply")
        cut(mesh, VISITOR, 1, [pin(10, VISITOR, PAST), pin(20, OWNER, IDLE)], [5])
        ordinary = expect(mesh.advance(VISITOR, ORIGINAL), "value", value=46, prefix=[past, idle])
        edited = expect(mesh.advance(VISITOR, EDITED), "wrote", grant=5, value=146, prefix=[past, idle])

        # The same edited resident reaches the owner under a different future
        # clock. Its donor can hand over the answer even while the grant is absent.
        cut(mesh, OWNER, 1, [pin(10, VISITOR, PAST), pin(20, VISITOR, SWAP)], [])
        ticket = mesh.send_capsule_query(OWNER, HOME)
        denied = expect(mesh.receive_capsule_query(ticket), "denied", grant=5, prefix=[past, swap])
        # Obtain the other history's clock from its own immutable publication.
        # The owner will be able to recheck both histories with the donor offline.
        cut(mesh, OWNER, 2, [pin(10, VISITOR, OTHER_PAST), pin(20, VISITOR, SWAP),
                              pin(110, VISITOR, CALIBRATED)], [5])
        mesh.invoke(OWNER, {"op": "start-capsule", "branch": OTHER_HISTORY, "program": source["program"]})
        other_ticket = mesh.send_capsule_query(OWNER, OTHER_HISTORY)
        other = mesh.receive_capsule_query(other_ticket)
        if other["prefix"][:1] != [other_past]:
            raise ValueError("the other publication did not supply its clock")
        instrument = [{"ask": {"key": 110, "cases": [], "default": 1}},
                      {"return": {"bias": 0, "reply": 1, "clock": 0}}]
        mesh.invoke(OWNER, {"op": "start-capsule", "branch": INSTRUMENT, "program": instrument})
        expect(mesh.advance(OWNER, INSTRUMENT), "value", value=70, prefix=[[110, 70, 0]])
        return {"outbound": outbound, "inbound": inbound, "ordinary": ordinary,
                "edited": edited, "denied": denied, "other_history": other}


def resume(directory):
    if not (directory / f"{OWNER}.sqlite").is_file():
        raise ValueError("expected the receiving owner's captured journal")
    with Mesh(members(directory, (OWNER,))) as mesh:
        result = {}
        current = mesh.invoke(OWNER, {"op": "capsule-cut"})
        if current["version"] == 3:
            # The same reply on a different *past* clock misses the consumed
            # prefix. The swap at question 20 is still pinned at its own root.
            result["stale"] = expect(mesh.advance(OWNER, HOME), "stale", offset=0)
            current = cut(mesh, OWNER, 3, [pin(110, VISITOR, CALIBRATED), pin(20, VISITOR, SWAP)], [],
                          charts=CALIBRATION)
        if current["version"] == 4:
            result["reconstructed"] = expect(mesh.advance(OWNER, HOME), "denied", grant=5,
                                             prefix=[[10, 7, 1], [20, 41, 1]],
                                             raw_prefix=[[110, 70, 0], [20, 41, 1]])
            cut(mesh, OWNER, 4, current["pins"], [5], charts=current["charts"])
        elif current["version"] != 5:
            raise ValueError(f"expected a parked or resumed example, got cut {current['version']}")
        result["write"] = expect(mesh.advance(OWNER, HOME), "wrote", grant=5, value=148,
                                 prefix=[[10, 7, 1], [20, 41, 1]],
                                 raw_prefix=[[110, 70, 0], [20, 41, 1]])
        image = mesh.invoke(OWNER, {"op": "inspect", "branch": HOME})
        if sum(e["op"] == "capsule-write" for e in image["events"]) != 1:
            raise ValueError("expected one committed write on the return journey")
        return result


def run(directory):
    return {"capture": capture(directory), "resume": resume(directory)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="transfer the capsule and park both vats")
    mode.add_argument("--resume", type=Path, help="reopen the receiving vat")
    mode.add_argument("--directory", type=Path, help="run the handoff and keep both journals")
    args = parser.parse_args()
    if args.capture is not None:
        result = capture(args.capture)
    elif args.resume is not None:
        result = resume(args.resume)
    elif args.directory is not None:
        result = run(args.directory)
    else:
        with TemporaryDirectory() as directory:
            result = run(Path(directory))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
