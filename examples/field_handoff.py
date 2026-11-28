"""Carry a stream of dependent reply fields after its first field has arrived."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh

SENDER, RECEIVER = 1, 2
CAPTURE, CONVERSION, SENSOR, FIELDS, IMPORTED = 10, 20, 21, 22, 30
CONVERSION_ROOT, REPLY_ROOT, SENSOR_ROOT, FIELDS_ROOT = 70, 80, 81, 82
OFFER = [13, 0, 1, 3, 100, 101]
ACTUAL_REPLY = 203
OBSERVATION = [71, 47, 0]
WITNESS = [13, 50, 88]

# The next address depends on both histories: the incoming sensor value
# combines with the flight clock to name the statement at the callback’s root.
ADDRESS = {"ground": [{"var": "result"}, {"add": [{"var": "reading"}, {"var": "clock"}]}]}
SCHEMA = {"read": {"as": "reading", "type": "Nat", "then": {
    "read": {"as": "witness", "type": ADDRESS, "then": {
        "return": {"type": ADDRESS, "term": {"var": "witness"}}}}}}}


def field(mesh, world, branch, revision, value):
    return mesh.invoke(world, {"op": "supply-field", "branch": branch, "revision": revision, "value": value})


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{world}.sqlite").exists() for world in (SENDER, RECEIVER)):
        raise ValueError("capture requires fresh member journals")
    request = load(ROOT / "calculus/examples/grow-request.json")
    facts = request.pop("facts") + [[2, 13, ACTUAL_REPLY - 1], [3, 13, ACTUAL_REPLY]]
    request.update(fresh=[], seams=[], select={"old": 2}, reply=999)
    request["old"][0]["term"] = {"add": [{"var": 2}, {"lit": 10}]}

    with Mesh(members(directory, (SENDER, RECEIVER))) as mesh:
        mesh.invoke(SENDER, {"op": "growth-cut", "version": 0, "facts": [*facts, WITNESS]})
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 0, "facts": facts})
        mesh.invoke(RECEIVER, {"op": "start-conversion", "branch": CAPTURE, "count": 1, "request": request})
        mesh.invoke(RECEIVER, {"op": "publish-conversion-replies", "root": REPLY_ROOT,
                               "replies": [{"offer": OFFER, "reply": ACTUAL_REPLY}]})
        mesh.carry_conversion(RECEIVER, CAPTURE, CONVERSION_ROOT, SENDER, CONVERSION,
                              reply_provider={"world": RECEIVER, "root": REPLY_ROOT})
        flight = expect(mesh.advance(SENDER, CONVERSION), "returned", reply=203, source_reply=202,
                        clock_code=3, value=13)
        first = expect(mesh.invoke(SENDER, {"op": "start-fields", "branch": FIELDS, "conversion": CONVERSION,
                                           "schema": SCHEMA}), "awaiting-field", address=["nat"], revision=0)

        # The first field comes from a separate query addressed to a sensor
        # publication. Its measured value is handed to the suspended schema.
        key = OBSERVATION[0]
        mesh.invoke(RECEIVER, {"op": "publish-capsule-replies", "root": SENSOR_ROOT, "facts": [OBSERVATION]})
        mesh.invoke(SENDER, {"op": "capsule-cut", "version": 0, "facts": [], "grants": [],
                             "pins": [{"key": key, "world": RECEIVER, "root": SENSOR_ROOT}]})
        reader = [{"ask": {"key": key, "cases": [], "default": 1}},
                  {"return": {"bias": 0, "reply": 1, "clock": 0}}]
        mesh.invoke(SENDER, {"op": "start-capsule", "branch": SENSOR, "program": reader})
        reading = expect(mesh.advance(SENDER, SENSOR), "value", prefix=[OBSERVATION])
        next_field = expect(mesh.invoke(SENDER, {"op": "supply-field", "branch": FIELDS, "revision": 0,
                                                "from_capsule": SENSOR}), "awaiting-field",
                            address=["ground", *WITNESS[:2]], revision=1)
        install = expect(mesh.carry_fields(SENDER, FIELDS, FIELDS_ROOT, RECEIVER, IMPORTED), "installed")
        received = expect(mesh.advance(RECEIVER, IMPORTED), "awaiting-field",
                          address=next_field["address"], revision=1, received_fields=[reading["value"]])
        if received["archive"] != next_field["archive"]:
            raise ValueError("receiver opened a different field checkpoint")
        return {"offer": OFFER, "archived_reply": request["reply"], "actual_reply": flight["reply"],
                "source_reply": flight["source_reply"], "clock": flight["clock_code"],
                "callback_result": flight["value"], "first_address": first["address"],
                "sensor_root": [RECEIVER, SENSOR_ROOT], "observed": reading["prefix"],
                "custody": [SENDER, FIELDS_ROOT, RECEIVER, IMPORTED], "revision": install["revision"],
                "next_address": received["address"]}


def resume(directory):
    if not (directory / f"{RECEIVER}.sqlite").is_file():
        raise ValueError("resume requires the receiving vat's journal")
    # This router knows only the receiver. Both the issued flight and its
    # consumed stream prefix must reopen without contacting the sender.
    with Mesh(members(directory, (RECEIVER,))) as mesh:
        cut = mesh.invoke(RECEIVER, {"op": "growth-cut"})
        missing = []
        if WITNESS not in cut["facts"]:
            refused = expect(field(mesh, RECEIVER, IMPORTED, 1, WITNESS[2]),
                             "missing-facts", revision=1, missing_facts=[WITNESS])
            missing = refused["missing_facts"]
            mesh.invoke(RECEIVER, {"op": "growth-cut", "version": cut["version"],
                                   "facts": [*cut["facts"], WITNESS]})
        result = expect(field(mesh, RECEIVER, IMPORTED, 1, WITNESS[2]), "returned",
                        address=["ground", *WITNESS[:2]], value=WITNESS[2], revision=2)
        replay = expect(field(mesh, RECEIVER, IMPORTED, 1, WITNESS[2]), "returned",
                        address=result["address"], value=result["value"], revision=2, duplicate=True)
        state = mesh.invoke(RECEIVER, {"op": "inspect", "branch": IMPORTED})
        retained, = state["input_runs"]
        run = retained["run"]
        offer, = run["evidence"]
        q = offer["question"]
        if (retained["index"] != 0 or (run["world"], run["branch"]) != (SENDER, SENSOR)
                or run["prefix"] != [OBSERVATION] or offer["row"] != OBSERVATION
                or (q["world"], q["root"], q["key"], q["caller"], q["branch"], q["slot"]) !=
                   (RECEIVER, SENSOR_ROOT, OBSERVATION[0], SENDER, SENSOR, 0)):
            raise ValueError("the imported field lost its sensor run or its addressed reply")
        if sum(e["op"] == "fields-return" for e in state["events"]) != 1:
            raise ValueError("the receiver expected one field settlement")
        return {"missing_facts": missing, "sensor_turn": q, "address": result["address"],
                "value": result["value"], "revision": replay["revision"], "duplicate": replay["duplicate"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="park the reply after one field and transfer it")
    mode.add_argument("--resume", type=Path, help="resume from the receiving journal alone")
    mode.add_argument("--directory", type=Path, help="run both phases and keep the journals")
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
