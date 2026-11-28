"""Carry and regraft a two-input forecast, then spend it one field at a time."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import field_forecast_vats as forecast, field_handoff, field_regraft_vats as regraft
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh


SENDER, RECEIVER, DONOR = regraft.ISSUER, forecast.OWNER, forecast.PROVIDER
SOURCE, CARRIED, NEW = 61, 62, 63
PROOF_ROOT, LAST_PROOF_ROOT = 120, 121
GROUND = [17, 7, 99]
EVENT = {"result": {"type": {"ground": GROUND[:2]}, "value": GROUND[2]}}
PAIR = [{"var": 0}, {"lit": 99}]
LAST = [{"lit": 99}]


def schema(address):
    result = {"return": {"type": address, "term": {"var": "token"}}}
    for name, typ in (("token", address), ("choice", "Nat"), ("reading", "Nat")):
        result = {"read": {"as": name, "type": typ, "then": result}}
    return result


def guard(mesh, world, branch, revision, root, slots):
    return expect(mesh.invoke(world, {"op": "guard-field-forecast", "branch": branch, "revision": revision,
        "provider": {"world": DONOR, "root": root}, "arity": 1, "slots": slots, "event": EVENT}), "guarded")


def supply(mesh, world, branch, revision, value, filling):
    return mesh.invoke(world, {"op": "supply-field", "branch": branch, "revision": revision,
                               "value": value, "filling": filling})


def admit(mesh, world, branch):
    ticket = mesh.send_field_forecast(world, branch)
    decision = expect(mesh.receive_field_forecast(ticket), "forecast-admitted",
                      descriptor={"event": EVENT, "unpaid": []})
    return ticket, decision["archive"]


def run(directory):
    old, new, _ = regraft.prepare(directory)
    literal = {"ground": [{"lit": 17}, {"lit": 7}]}
    relative = {"ground": [{"var": "result"}, {"var": "clock"}]}
    with Mesh(members(directory, (SENDER, RECEIVER, DONOR))) as mesh:
        for world in (SENDER, RECEIVER):
            regraft.replace_facts(mesh, world, grant=[GROUND])
        for root, slots in ((PROOF_ROOT, PAIR), (LAST_PROOF_ROOT, LAST)):
            mesh.invoke(DONOR, {"op": "publish-field-forecast", "root": root, "arity": 1,
                                "slots": slots, "event": EVENT, "certificate": forecast.PROOF})

        expect(mesh.invoke(SENDER, {"op": "start-fields", "branch": SOURCE,
            "conversion": field_handoff.CONVERSION, "schema": schema(literal)}), "awaiting-field")
        expect(mesh.invoke(SENDER, {"op": "supply-field", "branch": SOURCE, "revision": 0,
            "from_capsule": field_handoff.SENSOR}), "awaiting-field", received_fields=[47])
        guard(mesh, SENDER, SOURCE, 1, PROOF_ROOT, PAIR)
        source_ticket, source_proof = admit(mesh, SENDER, SOURCE)

        expect(mesh.carry_fields(SENDER, SOURCE, 122, RECEIVER, CARRIED), "installed", revision=1)
        expect(supply(mesh, RECEIVER, CARRIED, 1, 137, [137]), "awaiting-forecast")
        carried_ticket, carried_proof = admit(mesh, RECEIVER, CARRIED)

        opened = expect(mesh.invoke(RECEIVER, dict(regraft.regraft_request(), branch=NEW,
            source={"branch": CARRIED, "revision": 1, "root": 123}, schema=schema(relative))),
            "awaiting-field", mapped_fields=[74], revision=1)
        waiting = expect(supply(mesh, RECEIVER, NEW, 1, 251, [251]), "awaiting-forecast")
        if waiting["question"]["field"] != opened["archive"]:
            raise ValueError("new forecast addresses a different clocked field archive")
        new_ticket, new_proof = admit(mesh, RECEIVER, NEW)
        if source_proof != carried_proof or new_proof == source_proof:
            raise ValueError("the carried and regrafted certificates have unexpected subjects")

        choices = []
        for world, branch, reading, filling in (
                (SENDER, SOURCE, 47, 81), (RECEIVER, CARRIED, 47, 137), (RECEIVER, NEW, 74, 251)):
            step = expect(supply(mesh, world, branch, 1, filling, [filling]), "awaiting-field",
                          revision=2, received_fields=[reading, filling], address=["ground", 17, 7])
            state = mesh.invoke(world, {"op": "inspect", "branch": branch})
            record, = state["forecast_receipts"]
            if record["projected"] != [filling, 99] or record["filling"] != [filling] or state["completed"]:
                raise ValueError("a two-input forecast must preview both values and commit only the first")
            choices.append({"filling": filling, "preview": record["projected"], "committed": step["received_fields"]})

        # The donor can also become a custodian. Installing the remainder
        # replays its own earlier proof offer and the receiver's field turn.
        copy = expect(mesh.carry_fields(RECEIVER, NEW, 124, DONOR, 64), "installed", revision=2)
        recorded = mesh.invoke(DONOR, {"op": "inspect", "branch": 64})["forecast_receipts"]
        if len(recorded) != 1 or recorded[0]["projected"] != [251, 99]:
            raise ValueError("the transferred remainder lost its two-slot proof")

        guard(mesh, RECEIVER, NEW, 2, LAST_PROOF_ROOT, LAST)
        spent = expect(mesh.receive_field_forecast(new_ticket), "forecast-spent", revision=1, duplicate=True)
        expect(supply(mesh, RECEIVER, NEW, 2, 99, [0]), "awaiting-forecast", revision=2)
        last_ticket, _ = admit(mesh, RECEIVER, NEW)

    # The final real field can commit with the donor and the old sender offline.
    with Mesh(members(directory, (RECEIVER,))) as mesh:
        finished = expect(supply(mesh, RECEIVER, NEW, 2, 99, [0]), "returned", revision=3,
                          received_fields=[74, 251, 99], value=99)
        expect(supply(mesh, RECEIVER, NEW, 2, 99, [0]), "returned", duplicate=True)
    return {"clocks": [old["clock"], new["clock_code"]], "prediction": EVENT, "choices": choices,
            "tickets": [source_ticket, carried_ticket, new_ticket, last_ticket],
            "transferred_revision": copy["revision"], "previous_delivery": spent["status"],
            "settled": finished["received_fields"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, help="use a fresh directory and keep the three journals")
    args = parser.parse_args()
    if args.directory:
        result = run(args.directory)
    else:
        with TemporaryDirectory() as tmp:
            result = run(Path(tmp))
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
