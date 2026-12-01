"""Two surveyors can return the same clearance and justify different next calls."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from calculus.check import check
from examples.scoped_handoff import OPEN
from examples.scoped_operation import call, declaration, var
from runtime import json_words, scoped_family
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram

PAD, CLEARANCE = 7, 88
FAMILY = ["Family", "Nat", 0, [[41, True, 31, {"journal": [0, "answer"]}, "result"]]]
GROWN = ["Family", "Nat", 1, [*FAMILY[3], [52, True, 32, {"journal": [0, "answer"]},
                                               {"add": ["result", 1]}]]]
WEST_FACT, EAST_FACT, EXTRA_FACT = [31, 8, 88], [31, 10, 88], [32, 8, 89]


def source(offset=0):
    """Both methods issue the same public clearance. Their calibration runs differ."""
    issuer, station, sensor, pilot = [11, 0], [22, 0], [33, 0], [44, 0]
    plain = ("Nat", "Nat")
    sensor_code = OperationProgram.compile({"tile": "Nat"}, {}, "Nat", {"return": {"add": [var("tile"), 1]}})
    survey_code = OperationProgram.compile(
        {"tile": "Nat"}, {"measure": plain}, "Nat",
        call("measure", {"add": [var("tile"), offset]}, "reading", {"return": CLEARANCE}))
    flight_code = OperationProgram.compile(
        {"tile": "Nat"}, {"survey": ("Nat", FAMILY), "measure": plain}, "Nat",
        call("survey", var("tile"), "clearance",
             {"if": [{"eq": [{"warrant": ["clearance", 41, "question"]}, 8]},
                     call("measure", var("clearance"), "verified", {"return": var("verified")}),
                     {"return": var("clearance")}]}))

    def run(at, expr, alias, **links):
        return {"kind": "run", "at": at, "source": expr, "as": alias, "links": links, "values": {}}

    def send(sender, target, handle, alias):
        return {"kind": "send", "from": sender, "to": target, "handle": handle, "as": alias}

    def install(at, handle, code, alias, **links):
        return run(at, {"install": {"op": "service", "handler": code.source(), "argument": "tile",
                                    "as": "local", "then": {"export": "local"}}}, alias, service=handle, **links)

    return {"setup": [
        run(issuer, declaration("Nat", FAMILY), "survey"),
        run(issuer, declaration("Nat", "Nat"), "instrument"),
        send(issuer, sensor, "instrument", "instrument-at-sensor"),
        install(sensor, "instrument-at-sensor", sensor_code, "sensor"),
        send(sensor, station, "sensor", "instrument-at-station"),
        send(issuer, station, "survey", "survey-at-station"),
        install(station, "survey-at-station", survey_code, "station", measure="instrument-at-station"),
        send(station, pilot, "station", "survey-at-pilot"),
        send(sensor, pilot, "sensor", "instrument-at-pilot"),
    ], "client": {"at": pilot, "program": flight_code.source(), "values": {"tile": PAD},
                  "links": {"survey": "survey-at-pilot", "measure": "instrument-at-pilot"}}}


def policy(*facts):
    return {**OPEN, "grounds": list(facts)}


def step(mesh, world, branch, head, **options):
    return mesh.invoke(world, {"op": "step-scoped", "branch": branch, "ticket": head["ticket"], **options})


def set_cut(mesh, world, branch, head, replay, live):
    return mesh.invoke(world, {"op": "set-scoped-authority", "branch": branch, "ticket": head["ticket"],
                               "replay_policy": replay, "live_policy": live})


def survey_return(mesh, world, branch, offset, granted):
    head = mesh.invoke(world, {"op": "start-scoped", "branch": branch, "source": source(offset),
                               "replay_policy": granted, "live_policy": granted})
    outer = step(mesh, world, branch, head)
    inner = step(mesh, world, branch, outer)
    reading = step(mesh, world, branch, inner)
    assert outer["event"]["question"][-1] == PAD
    assert inner["event"]["question"][-1] == PAD + offset
    assert reading["event"]["row"] == [*inner["event"]["question"], PAD + offset + 1]
    return step(mesh, world, branch, reading)


def consume(kernel, proof, edition, cut, index):
    """Reopen the receipt, then apply a typed projection to all its Ground witnesses."""
    assessment = scoped_family.reopen(kernel, proof["archive"], edition, proof["row"], proof["journal"], cut)
    if assessment.missing:
        return {"missing": [list(row) for row in assessment.missing]}
    grounds = [list(slot[1:]) for slot in assessment.slots]
    types = [{"ground": [{"lit": r}, {"lit": q}]} for r, q, _ in grounds]
    quote = {"context": types, "term": {"var": index}, "type": types[index]}
    result = check({"op": "run", "context": [], "quote": quote,
                    "arguments": [{"known": fact} for fact in grounds],
                    "type": types[index], "facts": grounds}, kernel=kernel)
    assert result["accepted"] and result["value"] == grounds[index][2]
    return {"type": types[index], "value": result["value"]}


def run(directory):
    home, visitor = 71, 72
    west, east, relocated = 1, 2, 3
    kernel = NativeKernel(native_worker())
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (home, visitor)}
    for member in members.values():
        member["argv"].extend(["--kernel", str(kernel.executable)])
    full = policy(WEST_FACT, EAST_FACT, EXTRA_FACT)

    with Mesh(members) as mesh:
        parked = survey_return(mesh, home, west, 0, OPEN)
        assert parked["status"] == "family-wait" and parked["event"]["missing"] == [WEST_FACT]
        east_answer = survey_return(mesh, home, east, 2, full)
        assert east_answer["event"]["proof"]["claims"] == [[41, *EAST_FACT]]
        assert parked["event"]["row"] == east_answer["event"]["row"]
        east_done = step(mesh, home, east, east_answer)
        assert east_done["status"] == "done" and east_done["event"]["value"] == CLEARANCE

        # The new custodian holds the original saved return. It chooses a later edition.
        child = mesh.carry_scoped(home, west, 61, visitor, relocated,
                                  replay_policy=full, live_policy=policy(WEST_FACT))
        assert child["ticket"]["origin"] == {"world": home, "branch": west, "root": 61}
        grown = step(mesh, visitor, relocated, child, edition=GROWN)
        assert grown["status"] == "family-wait" and grown["event"]["missing"] == [EXTRA_FACT]
        assert grown["event"]["journal"] == parked["event"]["journal"]
        assert grown["family_reads"] == [{"requested": [WEST_FACT, EXTRA_FACT], "present": [WEST_FACT]}]

        parent = set_cut(mesh, home, west, parked, full, policy(WEST_FACT))
        west_answer = step(mesh, home, west, parent)
        old_proof = west_answer["event"]["proof"]
        assert old_proof["claims"] == [[41, *WEST_FACT]] and old_proof["original"] == old_proof["family"]
        requested = step(mesh, home, west, west_answer)
        assert requested["status"] == "asked" and requested["event"]["question"][-1] == CLEARANCE
        measured = step(mesh, home, west, requested)
        west_done = step(mesh, home, west, measured)
        assert west_done["status"] == "done" and west_done["event"]["value"] == CLEARANCE + 1

    with Mesh({visitor: members[visitor]}) as mesh:
        held = mesh.invoke(visitor, {"op": "reopen-scoped", "branch": relocated})
        assert held == grown
        revoked = set_cut(mesh, visitor, relocated, held, full, policy(EXTRA_FACT))
        needs_old = step(mesh, visitor, relocated, revoked)
        assert needs_old["event"]["missing"] == [WEST_FACT]
        assert needs_old["family_reads"] == [{"requested": [WEST_FACT, EXTRA_FACT], "present": [EXTRA_FACT]}]
        funded = set_cut(mesh, visitor, relocated, needs_old, full, policy(WEST_FACT, EXTRA_FACT))
        paid = step(mesh, visitor, relocated, funded)
        proof = paid["event"]["proof"]
        assert proof["row"] == old_proof["row"] and proof["original"] == old_proof["original"]
        assert proof["family"] != old_proof["family"] and proof["claims"] == [[41, *WEST_FACT], [52, *EXTRA_FACT]]
        head = step(mesh, visitor, relocated, paid)
        measured = step(mesh, visitor, relocated, head)
        done = step(mesh, visitor, relocated, measured)
        assert done["event"]["rows"] == west_done["event"]["rows"] and done["event"]["value"] == CLEARANCE + 1
        frozen = set_cut(mesh, visitor, relocated, done, full, OPEN)
        assert mesh.invoke(visitor, {"op": "reopen-scoped", "branch": relocated}) == frozen

    before = consume(kernel, old_proof, FAMILY, [WEST_FACT], 0)
    extra = consume(kernel, proof, GROWN, [WEST_FACT, EXTRA_FACT], 1)
    absent = consume(kernel, proof, GROWN, [EXTRA_FACT], 1)
    assert absent == {"missing": [WEST_FACT]}
    return {"same_public_receipt": proof["row"], "original_edition": {
                "west": {"calibration": old_proof["journal"][0], "claims": old_proof["claims"],
                         "next_question": requested["event"]["question"], "value": west_done["event"]["value"]},
                "east": {"calibration": east_answer["event"]["proof"]["journal"][0], "claims": [[41, *EAST_FACT]],
                         "value": east_done["event"]["value"]}},
            "later_edition": {"origin": child["ticket"]["origin"], "first_wait": grown["event"]["missing"],
                              "after_revocation": needs_old["event"]["missing"], "claims": proof["claims"],
                              "replayed_frozen_value": frozen["event"]["value"]},
            "typed_projections": {"old": before, "additional": extra, "without_old_evidence": absent}}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
