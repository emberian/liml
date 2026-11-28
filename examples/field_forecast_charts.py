"""Keep a donor's forecast while changing how a field branch interprets its input."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import field_forecast_forks as forks, field_handoff, field_regraft_vats as regraft
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh


HOME, AWAY, DONOR = forks.SENDER, forks.RECEIVER, forks.DONOR
SOURCE, CARRIED, BACK, EXACT, CHANGED = 71, 72, 73, 74, 75
DONOR_ROOT = 130
READING = forks.schema({"ground": [{"lit": 17}, {"lit": 7}]})
FACT = [70, 71, 72]

# A three-coordinate filling (a,b,c) means (a+c,b) to the donor. Computing b
# requires FACT even though the donor's slots only inspect the first ordinate.
TO_DONOR = {"arity": 3, "terms": [
    {"add": [{"var": 0}, {"var": 2}]},
    {"let": [{"known": FACT}, {"var": 2}]},
]}
# A single coordinate x means (x,5,x+1) to the intermediate chart.
TO_THREE = {"arity": 1, "terms": [{"var": 0}, {"lit": 5}, {"add": [{"var": 0}, {"lit": 1}]}]}


def donor_guard(branch, slots):
    return {"op": "guard-field-forecast", "branch": branch, "revision": 1,
            "arity": 2, "slots": slots, "event": forks.EVENT, "provider": {"world": DONOR, "root": DONOR_ROOT}}


def append_chart(branch, prior, chart):
    return {"op": "chart-field-forecast", "branch": branch, "revision": 1, "charts": prior, "chart": chart}


def submitted(branch):
    return {"op": "supply-field", "branch": branch, "revision": 1, "value": 17,
            "filling": [8], "charts": [TO_THREE, TO_DONOR]}


def rejects(mesh, world, request, reason):
    try:
        mesh.invoke(world, request)
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise ValueError(f"expected the vat to refuse {request['op']} because {reason}")


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    regraft.prepare(directory)
    with Mesh(members(directory, (HOME, AWAY, DONOR))) as mesh:
        for world in (HOME, AWAY):
            regraft.replace_facts(mesh, world, grant=[forks.GROUND, FACT])
        expect(mesh.invoke(HOME, {"op": "start-fields", "branch": SOURCE,
            "conversion": field_handoff.CONVERSION, "schema": READING}), "awaiting-field")
        source = expect(mesh.invoke(HOME, {"op": "supply-field", "branch": SOURCE,
            "revision": 0, "from_capsule": field_handoff.SENSOR}), "awaiting-field", received_fields=[47])
        mesh.invoke(DONOR, {"op": "publish-field-forecast", "root": DONOR_ROOT, "field": source["archive"],
            "arity": 2, "slots": forks.PAIR, "event": forks.EVENT,
            "certificate": {"uniform": {"seed": [0, 0], "branches": []}}})
        expect(mesh.invoke(HOME, donor_guard(SOURCE, forks.PAIR)), "guarded")
        original_ticket, original_proof = forks.admit(mesh, HOME, SOURCE)

    # Only the two custodians are online. The first handoff installs a chart;
    # the second preserves the two-chart chain and its exact proof subject.
    with Mesh(members(directory, (HOME, AWAY))) as mesh:
        expect(mesh.carry_fields(HOME, SOURCE, 131, AWAY, CARRIED, chart=TO_DONOR), "installed")
        edit = append_chart(CARRIED, [TO_DONOR], TO_THREE)
        expect(mesh.invoke(AWAY, edit), "charted", charts=[TO_THREE, TO_DONOR])
        expect(mesh.invoke(AWAY, edit), "charted", duplicate=True)
        rejects(mesh, AWAY, dict(edit, chart={"arity": 1, "terms": [{"lit": 0}] * 3}), "chart history has changed")
        changed_slots = [{"add": [{"var": 0}, {"lit": 0}]}, {"lit": 99}]
        rejects(mesh, AWAY, donor_guard(CARRIED, changed_slots), "different forecast")
        expect(mesh.carry_fields(AWAY, CARRIED, 132, HOME, BACK), "installed")
        recovered = expect(mesh.invoke(HOME, {"op": "regraft-fields", "branch": EXACT,
            "source": {"branch": BACK, "root": 133, "revision": 1}, "conversion": field_handoff.CONVERSION,
            "schema": READING, "program": {"field": [0, 0]}}), "awaiting-field", received_fields=[47])
        if recovered["archive"] != source["archive"]:
            raise ValueError("identity regraft changed the original field subject")

        other = expect(mesh.invoke(AWAY, dict(regraft.regraft_request(), branch=CHANGED,
            source={"branch": CARRIED, "root": 132, "revision": 1}, schema=READING)),
            "awaiting-field", received_fields=[74])
        if other["archive"] == source["archive"]:
            raise ValueError("the clock-7 regraft retained the clock-3 field subject")
        pending = expect(mesh.invoke(AWAY, submitted(CHANGED)), "awaiting-forecast")
        if pending["question"]["field"] != other["archive"]:
            raise ValueError("the fresh donor question names the wrong regrafted field")

        regraft.replace_facts(mesh, HOME, revoke=[FACT])
        expect(mesh.invoke(HOME, {"op": "verify-framed-future", "archive": original_proof}), "uniform",
               descriptor={"event": forks.EVENT, "unpaid": []})
        rejects(mesh, HOME, dict(submitted(EXACT), charts=[]), "different forecast chart history")
        refused = expect(mesh.invoke(HOME, submitted(EXACT)), "forecast-chart-refused", revision=1,
                         stage=1, component=1, chart_fillings=[[8], [8, 5, 9]], coordinate_prefix=[17],
                         missing_chart_facts=[FACT])
        return {"original_ticket": original_ticket, "clock_change": [3, 7],
                "changed_flight": pending["status"], "revoked_chart_fact": FACT,
                "refusal": {k: refused[k] for k in ("status", "stage", "component", "coordinate_prefix",
                                                     "missing_chart_facts")}}


def resume(directory):
    if not (directory / f"{HOME}.sqlite").is_file():
        raise ValueError("resume requires the original custodian's journal")
    with Mesh(members(directory, (HOME,))) as mesh:
        expect(mesh.invoke(HOME, submitted(EXACT)), "forecast-chart-refused")
        regraft.replace_facts(mesh, HOME, grant=[FACT])
        step = expect(mesh.invoke(HOME, submitted(EXACT)), "awaiting-field",
                      received_fields=[47, 17], address=["ground", 17, 7], revision=2)
        state = mesh.invoke(HOME, {"op": "inspect", "branch": EXACT})
        record, = state["forecast_receipts"]
        if (record["chart_fillings"] != [[8], [8, 5, 9], [17, 5]]
                or record["original_filling"] != [17, 5] or record["projected"] != [17, 99]):
            raise ValueError("the spent receipt lost an intermediate filling or the donor projection")
        final = expect(mesh.invoke(HOME, {"op": "supply-field", "branch": EXACT, "revision": 2, "value": 99}),
                       "returned", value=99, received_fields=[47, 17, 99])
        expect(mesh.invoke(HOME, submitted(EXACT)), "awaiting-field", duplicate=True, revision=2)
        rejects(mesh, HOME, dict(submitted(EXACT), charts=[]), "different forecast chart history")
        audit = mesh.invoke(HOME, {"op": "field-history", "branch": EXACT})
        if audit["revision"] != 3 or [turn["value"] for turn in audit["turns"]] != [17, 99]:
            raise ValueError("the restored charted branch did not reproduce its two local turns")
        # The original local delivery remains inspectable with the donor offline.
        original = mesh.invoke(HOME, {"op": "inspect", "branch": SOURCE})["forecast_guard"]["reply"]
        if record["guard"].get("carried") != original:
            raise ValueError("the charted turn did not spend the donor's originally addressed proof bytes")
        return {"route": record["chart_fillings"], "projected": record["projected"],
                "donor_question": {k: original["question"][k] for k in ("caller", "branch", "slot", "world", "root")},
                "after_first_input": step["received_fields"], "settled": final["received_fields"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="move the charted proof and revoke one chart fact")
    mode.add_argument("--resume", type=Path, help="repair and settle with only the original custodian online")
    mode.add_argument("--directory", type=Path, help="run both phases and keep the vat journals")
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
