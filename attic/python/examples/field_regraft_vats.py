"""Move an observed field to another flight and settle each dependent reply separately."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples import field_handoff
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh

ISSUER, OWNER = field_handoff.SENDER, field_handoff.RECEIVER
TARGET_ISSUER = 3
PARENT = field_handoff.IMPORTED
CAPTURE, CONVERSION, CHILD = 34, 35, 36
CAPTURE_ROOT, REPLY_ROOT, FIELDS_ROOT = 91, 92, 93
OFFSET_RUN, OFFSET_ROOT = 41, 95
OFFSET_SAMPLE = [72, 80, 1]

# The post-clock of the selected callback contains two swaps. The request
# returns to source port zero, so its pushed warrant and pulled reply agree.
TARGET_OFFER = [13, 0, 0, 7, 100, 100]
# The old flight returned 203 at port one and pulled it back to 202. This
# second flight returns 202 at port zero, preserving the common source reply.
TARGET_REPLY = 202
GROUND_READING = [17, 7, 74]
GROUND_CONFIRMATION = [17, 88, 99]
OLD_DEST_WARRANT = [1, 13, 101]

# The two lexical environments start with result, reply, warrant, clock, port.
# A clock change selects the instrument's calibration table. Missing entries
# leave the map undefined.
MAP_READING = {"if": [
    {"field": [5, 3]}, {"field": [6, 3]}, {"field": [0, 0]},
    {"lookup": {"input": {"field": [0, 0]}, "table": [[47, 74]]}},
]}


def confirm(offset):
    address = {"ground": [{"var": "result"}, {"add": [offset, {"var": "clock"}]}]}
    return {"read": {"as": "confirmation", "type": address, "then": {
        "return": {"type": address, "term": {"var": "confirmation"}}}}}


TARGET_SCHEMA = {"read": {
    "as": "reading", "type": {"ground": [{"var": "result"}, {"var": "clock"}]},
    "then": {"if": {"equal": [{"var": "clock"}, {"lit": 7}],
                    "then": {"read": {"as": "offset", "type": "Nat", "then": confirm({"var": "offset"})}},
                    "else": confirm({"lit": 0})}},
}}


def regraft_request():
    return {"op": "regraft-fields", "branch": CHILD,
            "source": {"branch": PARENT, "revision": 1, "root": FIELDS_ROOT},
            "conversion": CONVERSION, "schema": TARGET_SCHEMA, "program": MAP_READING}


def replace_facts(mesh, world, *, grant=(), revoke=()):
    cut = mesh.invoke(world, {"op": "growth-cut"})
    kept = [row for row in cut["facts"] if row not in revoke]
    return mesh.invoke(world, {"op": "growth-cut", "version": cut["version"],
                               "facts": kept + [row for row in grant if row not in kept]})


def prepare(directory):
    # The source is open after consuming a separately addressed sensor run.
    if (directory / f"{TARGET_ISSUER}.sqlite").exists():
        raise ValueError("capture requires fresh member journals")
    old = field_handoff.capture(directory)
    request = load(ROOT / "calculus/examples/grow-request.json")
    request.pop("facts")
    request.update(fresh=[], seams=[], select={"old": 2}, reply=999)
    request["old"][0].update(clock=["swap", "swap"], term={"add": [{"var": 2}, {"lit": 10}]})

    with Mesh(members(directory, (ISSUER, OWNER, TARGET_ISSUER))) as mesh:
        for world in (ISSUER, OWNER):
            replace_facts(mesh, world, grant=[[2, 13, TARGET_REPLY]])
        mesh.invoke(ISSUER, {"op": "start-conversion", "branch": CAPTURE, "count": 1, "request": request})
        mesh.invoke(TARGET_ISSUER, {"op": "publish-conversion-replies", "root": REPLY_ROOT,
                                    "replies": [{"offer": TARGET_OFFER, "reply": TARGET_REPLY}]})
        mesh.carry_conversion(ISSUER, CAPTURE, CAPTURE_ROOT, OWNER, CONVERSION,
                              reply_provider={"world": TARGET_ISSUER, "root": REPLY_ROOT})
        target = expect(mesh.advance(OWNER, CONVERSION), "returned", reply=TARGET_REPLY,
                        source_reply=TARGET_REPLY, clock_code=7, value=17)
        flight = mesh.invoke(OWNER, {"op": "inspect", "branch": CONVERSION})["answer"]["question"]
        provider = [flight["world"], flight["root"]]
        if provider != [TARGET_ISSUER, REPLY_ROOT] or flight["offer"] != TARGET_OFFER:
            raise ValueError("the target conversion lost its addressed flight")
    return old, target, provider


def park(directory):
    old, target, provider = prepare(directory)
    # The custodian now has both real conversion receipts and the old sensor
    # archive. Grounding the transformed reading is a separate permission.
    with Mesh(members(directory, (OWNER, ISSUER))) as mesh:
        operation = regraft_request()
        rejected = expect(mesh.invoke(OWNER, operation), "missing-facts",
                          shore="target", missing_facts=[GROUND_READING])
        replace_facts(mesh, OWNER, grant=[GROUND_READING, GROUND_CONFIRMATION, field_handoff.WITNESS],
                      revoke=[OLD_DEST_WARRANT])
        opened = expect(mesh.invoke(OWNER, operation), "awaiting-field", revision=1,
                        received_fields=[74], address=["nat"])
        expect(mesh.invoke(OWNER, operation), "awaiting-field", duplicate=True)

        # Only the clock-7 arm asks for an offset. A new query in the owner
        # reads the issuer's sample of 80 and applies the instrument offset.
        key = OFFSET_SAMPLE[0]
        mesh.invoke(ISSUER, {"op": "publish-capsule-replies", "root": OFFSET_ROOT, "facts": [OFFSET_SAMPLE]})
        mesh.invoke(OWNER, {"op": "capsule-cut", "version": 0, "facts": [], "grants": [],
                            "pins": [{"key": key, "world": ISSUER, "root": OFFSET_ROOT}]})
        reader = [{"ask": {"key": key, "cases": [], "default": 1}},
                  {"return": {"bias": 1, "reply": 1, "clock": 0}}]
        mesh.invoke(OWNER, {"op": "start-capsule", "branch": OFFSET_RUN, "program": reader})
        expect(mesh.advance(OWNER, OFFSET_RUN), "value", prefix=[OFFSET_SAMPLE], value=81)
        waiting = expect(mesh.invoke(OWNER, {"op": "supply-field", "branch": CHILD, "revision": 1,
                                           "from_capsule": OFFSET_RUN}), "awaiting-field",
                         revision=2, received_fields=[74, 81], address=["ground", *GROUND_CONFIRMATION[:2]])
        # The old destination is port one. Its revoked warrant still blocks
        # the original parent while the port-zero target can already proceed.
        blocked_parent = expect(mesh.advance(OWNER, PARENT), "conversion-blocked")
        expect(blocked_parent["cause"], "missing-facts", missing_facts=[OLD_DEST_WARRANT])
        replace_facts(mesh, OWNER, grant=[OLD_DEST_WARRANT])
        original = expect(mesh.advance(OWNER, PARENT), "awaiting-field", revision=1,
                          received_fields=[47], address=["ground", *field_handoff.WITNESS[:2]])
        independent = expect(field_handoff.field(mesh, OWNER, PARENT, 1, field_handoff.WITNESS[2]),
                             "returned", revision=2, received_fields=[47, 88], value=88)
        replace_facts(mesh, OWNER, revoke=[GROUND_READING])

    return {"source": {"reply": old["actual_reply"], "source_reply": old["source_reply"], "clock": old["clock"],
                       "revoked": blocked_parent["cause"]["missing_facts"],
                       "next_address": original["address"], "value": independent["value"]},
            "target": {"reply": target["reply"], "source_reply": target["source_reply"], "clock": target["clock_code"],
                       "issuer": provider,
                       "missing": rejected["missing_facts"], "mapped": opened["received_fields"],
                       "born_address": opened["address"], "confirmation": waiting["address"]}}


def resume(directory):
    if not (directory / f"{OWNER}.sqlite").is_file():
        raise ValueError("resume requires the receiving vat's journal")
    with Mesh(members(directory, (OWNER,))) as mesh:
        refused = expect(field_handoff.field(mesh, OWNER, CHILD, 2, 99), "missing-facts",
                         missing_facts=[GROUND_READING], revision=2)
        replace_facts(mesh, OWNER, grant=[GROUND_READING])
        completed = expect(field_handoff.field(mesh, OWNER, CHILD, 2, 99), "returned",
                           received_fields=[74, 81, 99], revision=3, value=99)
        expect(field_handoff.field(mesh, OWNER, CHILD, 2, 99), "returned", duplicate=True, value=99)
        sibling = expect(mesh.advance(OWNER, PARENT), "returned", duplicate=True, received_fields=[47, 88])
        state = mesh.invoke(OWNER, {"op": "inspect", "branch": CHILD})
        lineage = state["regraft"]
        source = lineage["source"]
        retained, = source["input_runs"]
        run = retained["run"]
        offer, = run["evidence"]
        question = offer["question"]
        born, = state["input_runs"]
        new_run = born["run"]
        if (retained["index"] != 0 or run["prefix"] != [field_handoff.OBSERVATION]
                or offer["row"] != field_handoff.OBSERVATION or run["terminal"] != {"status": "value", "value": 47}
                or lineage["program"] != MAP_READING or source["base"]["receipt"]["clock_code"] != 3
                or state["base"]["receipt"]["clock_code"] != 7 or born["index"] != 1
                or (new_run["world"], new_run["branch"], new_run["prefix"]) != (OWNER, OFFSET_RUN, [OFFSET_SAMPLE])
                or new_run["terminal"] != {"status": "value", "value": 81}):
            raise ValueError("the mapped field lost its historical sensor run or acquired a spurious origin")
        return {"revoked": refused["missing_facts"], "received_fields": completed["received_fields"],
                "value": completed["value"], "source_fields": sibling["received_fields"],
                "sensor": {"run": [run["world"], run["branch"]], "address": [question["world"], question["root"]],
                           "observed": offer["row"], "mapped": completed["received_fields"][0]},
                "offset": {"run": [new_run["world"], new_run["branch"]], "observed": new_run["prefix"],
                           "value": new_run["terminal"]["value"]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="park after the clock change and revocation")
    mode.add_argument("--resume", type=Path, help="repair and settle using the receiver's journal")
    mode.add_argument("--directory", type=Path, help="run both phases and keep the journals")
    args = parser.parse_args()
    if args.capture:
        result = park(args.capture)
    elif args.resume:
        result = resume(args.resume)
    elif args.directory:
        result = {"capture": park(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            result = {"capture": park(directory), "resume": resume(directory)}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
