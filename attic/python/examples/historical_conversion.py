"""Resume a conversion script in a second vat, revoke its warrant, then retry after restart."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import members
from runtime import json_words
from runtime.mesh import Mesh


SOURCE = ROOT / "calculus/examples/historical-conversion.json"
SENDER, RECEIVER = 1, 2
ORIGINAL, CHILD, SEALED = 10, 20, 70
WARRANT = [1, 7, 13]
IDLE_OFFER = [7, 7, 0, 0, 2, 12, 12]
SWAP_OFFER = [7, 7, 0, 1, 3, 12, 13]
RETURN = [1, 7, 0, 1, 3, 12, 13, 20, 21, 20]


def run(mesh, world, branch, revision, budget):
    return mesh.invoke(world, {"op": "run-script", "branch": branch, "revision": revision, "budget": budget})


def expect(receipt, status, pc, words, detail=None):
    if (receipt["status"], receipt["checkpoint"]["pc"], receipt["words"], receipt["detail"]) != (
            status, pc, words, detail or []):
        raise ValueError(f"unexpected conversion script receipt {receipt}")
    return receipt


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{w}.sqlite").exists() for w in (SENDER, RECEIVER)):
        raise ValueError("capture needs two fresh journals")
    source = load(SOURCE)
    with Mesh(members(directory, (SENDER, RECEIVER))) as mesh:
        for world in (SENDER, RECEIVER):
            mesh.invoke(world, {"op": "growth-cut", "version": 0, "facts": source["facts"]})
        mesh.invoke(SENDER, {"op": "start-script", "branch": ORIGINAL, "program": source["program"],
                             "request": source["request"]})
        parked = expect(run(mesh, SENDER, ORIGINAL, 0, 2), "paused", 2, IDLE_OFFER)
        mesh.carry_script(SENDER, ORIGINAL, SEALED, RECEIVER, CHILD)
        installed = mesh.invoke(RECEIVER, {"op": "inspect", "branch": CHILD})
        if installed["checkpoint"] != parked["checkpoint"]:
            raise ValueError("the receiving vat did not install the sender's checkpoint")

        # Past 0 names the original captured prefix. Issue again there with a
        # different clock, then let the source guard choose a return instruction.
        issued = expect(run(mesh, RECEIVER, CHILD, 0, 1), "paused", 5, SWAP_OFFER)
        if issued["trace"][-1]["origin"] != [5, 0] or issued["trace"][-1]["phase"] != {"past": 0}:
            raise ValueError("historical issue lost its selected capture")
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 1,
                               "facts": [f for f in source["facts"] if f != WARRANT]})
        denied = expect(run(mesh, RECEIVER, CHILD, 1, 1), "refused", 5, SWAP_OFFER, [6, 1, *WARRANT])
        if denied["checkpoint"] != issued["checkpoint"] or denied["remaining_fuel"] != 0:
            raise ValueError("a refused return must spend fuel while retaining the issued frame")
        return {"sender_pc": parked["checkpoint"]["pc"], "first_offer": parked["words"],
                "receiving_pc": denied["checkpoint"]["pc"], "historical_offer": issued["words"],
                "revoked": denied["detail"]}


def resume(directory):
    if not (directory / f"{RECEIVER}.sqlite").is_file():
        raise ValueError("resume requires the receiving vat's journal")
    with Mesh(members(directory, (RECEIVER,))) as mesh:
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 2, "facts": load(SOURCE)["facts"]})
        # Redelivery of the old turn still yields its refusal after authority
        # returns. A fresh turn reuses the pending native return at PC 5.
        denied = expect(run(mesh, RECEIVER, CHILD, 1, 1), "refused", 5, SWAP_OFFER, [6, 1, *WARRANT])
        if not denied["duplicate"]:
            raise ValueError("the receiving journal lost the denied turn")
        accepted = expect(run(mesh, RECEIVER, CHILD, 2, 1), "done", 9, RETURN)
        repeated = run(mesh, RECEIVER, CHILD, 2, 1)
        if not repeated["duplicate"] or repeated["checkpoint"] != accepted["checkpoint"]:
            raise ValueError("redelivery changed the settled return")
        trace = [{k: event[k] for k in ("phase", "action", "origin", "result")} for event in accepted["trace"]]
        if [e["action"] for e in trace] != ["capture", "issue", "issue", "return"]:
            raise ValueError("the resumed script lost or repeated a committed operation")
        return {"trace": trace, "return": accepted["words"], "revision": accepted["revision"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--capture", type=Path, help="transfer custody and stop after a revoked return")
    group.add_argument("--resume", type=Path, help="restore authority using only the receiving journal")
    group.add_argument("--directory", type=Path, help="keep both journals after the demonstration")
    args = parser.parse_args()
    if args.capture:
        result = capture(args.capture)
    elif args.resume:
        result = resume(args.resume)
    elif args.directory:
        result = {"capture": capture(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            result = {"capture": capture(Path(tmp)), "resume": resume(Path(tmp))}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
