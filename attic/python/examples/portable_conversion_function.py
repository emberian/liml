"""Carry a partially applied clock selector and run it at two different live offers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from calculus.conversion_functions import package_type
from calculus.script import observed
from examples.capsule_handoff import members
from examples.historical_conversion import IDLE_OFFER, RETURN, SOURCE, SWAP_OFFER, WARRANT, run
from runtime import json_words
from runtime.mesh import Mesh


AUTHOR, IDLE, SWAPPED = 1, 2, 3
LIVE, CURRIED, SAVED, FUNCTION, ARGUMENT, APPLICATION, SCRIPT = 10, 11, 12, 20, 30, 40, 50
LIVE_ROOT, FUNCTION_ROOT, ARGUMENT_ROOT = 100, 200, 300
IDLE_RETURN = [1, 7, 0, 0, 2, 12, 12, 30, 30, 30]

CHOOSER = ROOT / "calculus/examples/clock-chooser.json"
SWAP_RETURN_SCRIPT = ROOT / "calculus/examples/swap-return-function.json"
IDLE_RETURN_SCRIPT = ROOT / "calculus/examples/idle-return-function.json"


def value(mesh, world, branch):
    return mesh.invoke(world, {"op": "output", "branch": branch})


def make_offer(mesh, world, source, fuel, expected):
    mesh.invoke(world, {"op": "growth-cut", "version": 0, "facts": source["facts"]})
    mesh.invoke(world, {"op": "start-script", "branch": LIVE,
                        "request": source["request"], "program": source["program"]})
    parked = run(mesh, world, LIVE, 0, fuel)
    if parked["status"] != "paused" or parked["words"] != expected:
        raise ValueError(f"world {world} failed to produce its live offer")


def form(mesh, world, branch, source, *, capture=False):
    captures = [{"branch": LIVE, "root": LIVE_ROOT, "phase": "now"}] if capture else []
    mesh.invoke(world, {"op": "start-function", "branch": branch,
                        "expression": load(source), "captures": captures})
    return value(mesh, world, branch)


def apply(mesh, world, function, argument, child):
    receipt = mesh.invoke(world, {"op": "apply-function", "branch": function,
                                  "argument": argument, "child": child})
    if receipt["application_backend"] != "native":
        raise ValueError(f"expected a native application receipt from vat {world}")
    return receipt


def returned(result, phase, slot, origin, expected):
    trace = result["trace"]
    if (result["status"] != "done" or result["words"] != expected or len(trace) != 1
            or trace[0]["phase"] != phase or trace[0]["source_phase"] != {"cap": slot}
            or trace[0]["origin"] != origin
            or trace[0]["action"] != "return" or trace[0]["result"] != expected):
        raise ValueError(f"unexpected application receipt {result}")
    return {"selected_offer": origin, "captured_slot": slot, "phase": phase,
            "reply": expected[8], "value": expected[9]}


def publish(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{world}.sqlite").exists() for world in (AUTHOR, IDLE, SWAPPED)):
        raise ValueError("publish requires fresh vat journals")
    source = load(SOURCE)
    with Mesh(members(directory, (AUTHOR, IDLE, SWAPPED))) as mesh:
        make_offer(mesh, AUTHOR, source, 3, SWAP_OFFER)
        make_offer(mesh, IDLE, source, 2, IDLE_OFFER)
        make_offer(mesh, SWAPPED, source, 3, SWAP_OFFER)
        form(mesh, AUTHOR, CURRIED, CHOOSER)
        saved = form(mesh, AUTHOR, SAVED, SWAP_RETURN_SCRIPT, capture=True)
        partial = apply(mesh, AUTHOR, CURRIED, SAVED, FUNCTION)
        closure = value(mesh, AUTHOR, FUNCTION)
        argument = form(mesh, IDLE, ARGUMENT, IDLE_RETURN_SCRIPT, capture=True)
        for world in (IDLE, SWAPPED):
            mesh.carry_function(AUTHOR, FUNCTION, FUNCTION_ROOT, world, FUNCTION)
            received = value(mesh, world, FUNCTION)
            if received != closure or package_type(received) != {"arrow": ["Script", "Script"]}:
                raise ValueError("published partial application changed in transit")
            # FCClosure stores its domain, residual body and lexical environment.
            tag, domain, body, env = received["value"]
            if (tag != 2 or domain != "Script" or not body or env != [saved["value"]]
                    or received["pool"] != saved["pool"] or len(received["pool"]) != 1):
                raise ValueError("receiving vat lost the residual lambda or its bound script")
        mesh.carry_function(IDLE, ARGUMENT, ARGUMENT_ROOT, SWAPPED, ARGUMENT)
        if value(mesh, SWAPPED, ARGUMENT) != argument:
            raise ValueError("supplied script changed in transit")
        backends = {}
        for world in (IDLE, SWAPPED):
            receipt = apply(mesh, world, FUNCTION, ARGUMENT, APPLICATION)
            backends[world] = receipt["application_backend"]
            mesh.invoke(world, {"op": "instantiate-function", "branch": APPLICATION, "child": SCRIPT,
                                "live": {"branch": LIVE, "root": LIVE_ROOT}})
            mesh.invoke(world, {"op": "growth-cut", "version": 1,
                                "facts": [row for row in source["facts"] if row != WARRANT]})

        denied = run(mesh, IDLE, SCRIPT, 0, 1)
        if (denied["status"], denied["detail"], denied["trace"], denied["blocked_source_phase"]) != (
                "refused", [6, 1, *WARRANT], [], {"cap": 0}):
            raise ValueError("expected denial of the foreign swapped return at the idle receiver")
        other = returned(run(mesh, SWAPPED, SCRIPT, 0, 1), {"past": 4}, 1, IDLE_OFFER, IDLE_RETURN)
        return {"function": {"world": AUTHOR, "root": FUNCTION_ROOT,
                             "application_backend": partial["application_backend"], "value": closure["value"],
                             "captures": [observed(frame) for frame in closure["pool"]]},
                "argument": {"world": IDLE, "root": ARGUMENT_ROOT,
                             "captures": [observed(frame) for frame in argument["pool"]]},
                "idle_receiver": {"live_clock": 2, "application_backend": backends[IDLE], "denial": denied["detail"]},
                "swap_receiver": {"live_clock": 3, "application_backend": backends[SWAPPED], **other}}


def restore(directory):
    if not (directory / f"{IDLE}.sqlite").is_file():
        raise ValueError("restore requires the idle receiver's journal")
    with Mesh(members(directory, (IDLE,))) as mesh:
        application = apply(mesh, IDLE, FUNCTION, ARGUMENT, APPLICATION)
        if not application["duplicate"]:
            raise ValueError("restarted receiver lost the original application receipt")
        revoked = mesh.invoke(IDLE, {"op": "growth-cut", "version": 2})
        mesh.invoke(IDLE, {"op": "growth-cut", "version": 2, "facts": [*revoked["facts"], WARRANT]})
        denied = run(mesh, IDLE, SCRIPT, 0, 1)
        if not denied["duplicate"] or denied["detail"] != [6, 1, *WARRANT]:
            raise ValueError("redelivery lost the receiver's original refusal")
        return {"application_backend": application["application_backend"],
                **returned(run(mesh, IDLE, SCRIPT, 1, 1), {"past": 2}, 0, SWAP_OFFER, RETURN)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--publish", type=Path, help="transfer the two values, apply them and stop after refusal")
    group.add_argument("--restore", type=Path, help="restore the missing warrant and resume at the idle receiver")
    group.add_argument("--directory", type=Path, help="keep the journals after both sessions")
    args = parser.parse_args()
    if args.publish:
        result = publish(args.publish)
    elif args.restore:
        result = restore(args.restore)
    elif args.directory:
        result = {"applications": publish(args.directory), "restored": restore(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            result = {"applications": publish(Path(tmp)), "restored": restore(Path(tmp))}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
