"""Resolve a forked conversion using measurements from two instrument vats."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import expect, members
from examples.coordinate_return import BAND, CALIBRATED, DST_WARRANT, OLD_CUT
from runtime import json_words
from runtime.mesh import Mesh

ORIGIN, OWNER, CALIBRATOR = 1, 2, 3
SOURCE, PARENT, CHILD = 10, 20, 21
CAPTURE_ROOT, FLIGHT_ROOT, BAND_ROOT, CALIBRATION_ROOT = 70, 80, 81, 90
SAMPLE_ROOT, CALIBRATION_RUN = 93, 31
SAMPLE = [44, 80, 1]
OFFER = [13, 0, 1, 3, 100, 101]
FLIGHT_REPLY = 203
FLIGHT_FACTS = [*OLD_CUT, [2, 13, 202], [3, 13, FLIGHT_REPLY]]


def child_request():
    return {
        "op": "start-coordinate", "branch": CHILD, "conversion": PARENT, "scope": 31,
        "domain": [200, 201], "history": [[201, 82, 81]],
        "readouts": [
            {"name": BAND, "program": {"const": 47}},
            {"name": CALIBRATED, "program": {"if": [
                {"field": [0, 0]}, {"field": [3, 0]}, {"field": [3, 1]}, {"field": [3, 2]}]}},
        ],
        "instruments": [
            {"channel": BAND, "world": ORIGIN, "root": BAND_ROOT},
            {"channel": CALIBRATED, "world": CALIBRATOR, "root": CALIBRATION_ROOT},
        ],
    }


def park(directory):
    directory.mkdir(parents=True, exist_ok=True)
    worlds = (ORIGIN, OWNER, CALIBRATOR)
    if any((directory / f"{w}.sqlite").exists() for w in worlds):
        raise ValueError("expected fresh vat journals")
    capture = load(ROOT / "calculus/examples/capture-conversion.json")
    capture["request"]["reply"] = 999
    with Mesh(members(directory, worlds)) as mesh:
        for world in (ORIGIN, OWNER):
            mesh.invoke(world, {"op": "growth-cut", "version": 0, "facts": FLIGHT_FACTS})
        mesh.invoke(ORIGIN, {"op": "start-conversion", "branch": SOURCE,
                             "request": capture["request"], "count": capture["count"]})
        mesh.invoke(ORIGIN, {"op": "publish-conversion-replies", "root": FLIGHT_ROOT,
                             "replies": [{"offer": OFFER, "reply": FLIGHT_REPLY}]})
        mesh.carry_conversion(ORIGIN, SOURCE, CAPTURE_ROOT, OWNER, PARENT,
                              reply_provider={"world": ORIGIN, "root": FLIGHT_ROOT})
        flight_ticket = mesh.send_conversion_reply(OWNER, PARENT)
        expected_parent = mesh.invoke(OWNER, {"op": "inspect", "branch": PARENT})["pending"]
        sealed = expect(mesh.invoke(OWNER, child_request()), "sealed")
        mesh.invoke(ORIGIN, {"op": "publish-measurement", "root": BAND_ROOT,
                             "frame": sealed["frame"], "channel": BAND, "value": 47})

        # The owner answers the sample query. The calibrator adds its offset
        # to the observed 80, then publishes that particular run's value.
        mesh.invoke(OWNER, {"op": "publish-capsule-replies", "root": SAMPLE_ROOT, "facts": [SAMPLE]})
        mesh.invoke(CALIBRATOR, {"op": "capsule-cut", "version": 0, "facts": [], "grants": [],
                                 "pins": [{"key": SAMPLE[0], "world": OWNER, "root": SAMPLE_ROOT}]})
        reader = [{"ask": {"key": SAMPLE[0], "cases": [], "default": 1}},
                  {"return": {"bias": 2, "reply": 1, "clock": 0}}]
        mesh.invoke(CALIBRATOR, {"op": "start-capsule", "branch": CALIBRATION_RUN, "program": reader})
        expect(mesh.advance(CALIBRATOR, CALIBRATION_RUN), "value", prefix=[SAMPLE], value=82)
        mesh.invoke(CALIBRATOR, {"op": "publish-measurement", "root": CALIBRATION_ROOT,
                                 "frame": sealed["frame"], "channel": CALIBRATED,
                                 "from_capsule": {"branch": CALIBRATION_RUN, "field": "value"}})
        mesh.invoke(CALIBRATOR, {"op": "capsule-cut", "version": 1, "facts": [], "grants": [], "pins": []})

        key = sealed["coordinate_key"]
        band = [4 + BAND, key, 47]
        calibration = [4 + CALIBRATED, key, 82]
        mesh.invoke(OWNER, {"op": "growth-cut", "version": 1, "facts": [*FLIGHT_FACTS, band]})
        first_ticket = mesh.send_measurement(OWNER, CHILD)
        coarse = expect(mesh.receive_measurement(first_ticket), "ambiguous",
                        candidates=[200, 201], discriminators=[CALIBRATED])
        second_ticket = mesh.send_measurement(OWNER, CHILD)
        if (first_ticket["world"], second_ticket["world"]) != (ORIGIN, CALIBRATOR):
            raise ValueError("measurements were issued at different instruments than the child pinned")

        # The second instrument has an answer in its own database. Withdraw
        # the old warrant while that answer is still in transit.
        without_warrant = [row for row in FLIGHT_FACTS if row != DST_WARRANT]
        mesh.invoke(OWNER, {"op": "growth-cut", "version": 2, "facts": [*without_warrant, band]})
        return {"flight": flight_ticket, "pending_parent": expected_parent,
                "tickets": [first_ticket, second_ticket], "modern": [band, calibration],
                "candidates": coarse["candidates"], "discriminators": coarse["discriminators"]}


def receive_after_restart(directory, parked):
    band, calibration = parked["modern"]
    without_warrant = [row for row in FLIGHT_FACTS if row != DST_WARRANT]
    ticket = parked["tickets"][1]
    with Mesh(members(directory, (OWNER, CALIBRATOR))) as mesh:
        blocked = expect(mesh.receive_measurement(ticket), "missing-facts")
        if sorted(blocked["missing_facts"]) != sorted([DST_WARRANT, calibration]):
            raise ValueError("the current cut must identify both the missing observation and old warrant")
        expect(mesh.receive_measurement(ticket), "missing-facts", duplicate=True,
               missing_facts=blocked["missing_facts"])
        mesh.invoke(OWNER, {"op": "growth-cut", "version": 3,
                            "facts": [*without_warrant, band, calibration]})
        expect(mesh.advance(OWNER, CHILD), "missing-facts", missing_facts=[DST_WARRANT])
        mesh.invoke(OWNER, {"op": "growth-cut", "version": 4,
                            "facts": [*FLIGHT_FACTS, band, calibration]})
        return blocked["missing_facts"]


def run(directory):
    parked = park(directory)
    missing = receive_after_restart(directory, parked)
    # The owner alone can settle from its retained reports after repair.
    with Mesh(members(directory, (OWNER,))) as mesh:
        child = expect(mesh.advance(OWNER, CHILD), "returned",
                       reply=201, source_reply=200, value=200, clock_code=3)
        authored, measured = child["reports"]
        origin = measured["run"]
        sample, = origin["evidence"]
        address = sample["question"]
        if ("run" in authored or (origin["world"], origin["branch"], origin["cut_version"]) !=
                (CALIBRATOR, CALIBRATION_RUN, 1) or origin["prefix"] != [SAMPLE] or
                origin["terminal"] != {"status": "value", "value": 82} or sample["row"] != SAMPLE or
                (address["world"], address["root"], address["caller"], address["branch"]) !=
                (OWNER, SAMPLE_ROOT, CALIBRATOR, CALIBRATION_RUN)):
            raise ValueError("calibration lost its originating query or addressed sample")
        expect(mesh.advance(OWNER, CHILD), "returned", duplicate=True, value=child["value"])
        parent = mesh.invoke(OWNER, {"op": "inspect", "branch": PARENT})
        if parent["pending"] != parked["pending_parent"] or parent["answer"] or parent["completed"]:
            raise ValueError("settling the coordinate child consumed its parent's flight")

    # A different sender had already answered the original request. Only
    # retrieving that flight ticket enables the parent's own return.
    with Mesh(members(directory, (ORIGIN, OWNER))) as mesh:
        parent = expect(mesh.receive_conversion_reply(parked["flight"]), "returned",
                        reply=203, source_reply=202, value=202, clock_code=3)
    return {"instrument_tickets": parked["tickets"], "band_candidates": parked["candidates"],
            "next_channels": parked["discriminators"], "missing_on_delivery": missing,
            "calibration": {"world": origin["world"], "branch": origin["branch"], "cut": origin["cut_version"],
                            "sample": sample["row"], "sample_root": [address["world"], address["root"]],
                            "value": origin["terminal"]["value"]},
            "child": {k: child[k] for k in ("reply", "source_reply", "value", "clock_code")},
            "parent": {k: parent[k] for k in ("reply", "source_reply", "value", "clock_code")}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, help="keep the three vat journals in this directory")
    args = parser.parse_args()
    if args.directory:
        result = run(args.directory)
    else:
        with TemporaryDirectory() as tmp:
            result = run(Path(tmp))
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
