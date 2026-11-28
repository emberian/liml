"""Return an issued callback after two measurements identify its old reply."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import check, load, result_json


BAND, CALIBRATED = 7, 9
SRC_WARRANT, DST_WARRANT = [0, 13, 100], [1, 13, 101]
OLD_CUT = [SRC_WARRANT, DST_WARRANT, [2, 13, 200], [3, 13, 201]]


def coordinate_return(backend="native"):
    def run(judgment, status):
        result = check(judgment, backend=backend)
        if result["status"] != status:
            raise RuntimeError(f"expected {status}, received {result_json(result)}")
        return result

    capture = load(ROOT / "calculus/examples/capture-conversion.json")
    capture["request"]["reply"] = 999
    frame = run(capture, "captured")["frame"]
    dispatch = run({"op": "issue-conversion", "frame": frame,
                    "facts": [SRC_WARRANT, DST_WARRANT]}, "issued")
    issued = dispatch["issued"]
    controls = []
    for candidate, status in ((200, "missing-facts"), (201, "returned")):
        old = run({"op": "return-conversion", "issued": issued, "reply": candidate,
                   "facts": OLD_CUT}, status)
        controls.append({"reply": candidate, "status": old["status"]})

    # One band covers both old replies. The independent instrument compares
    # a candidate to a reference and reads its calibration from lexical row 3.
    sealed = run({"op": "seal-coordinate", "issued": issued, "scope": 31,
                  "domain": [200, 201], "history": [[201, 82, 81]],
                  "readouts": [
                      {"name": BAND, "program": {"lookup": {"input": {"field": [0, 0]},
                                                           "table": [[200, 47], [201, 47]]}}},
                      {"name": CALIBRATED, "program": {"if": [
                          {"field": [0, 0]}, {"field": [3, 0]},
                          {"field": [3, 1]}, {"field": [3, 2]}]}}],
                  "facts": [SRC_WARRANT, DST_WARRANT]}, "sealed")
    chart = sealed["frame"]
    band_fact = [4 + BAND, sealed["coordinate_key"], 47]
    calibrated_fact = [4 + CALIBRATED, sealed["coordinate_key"], 82]
    both = [[BAND, 47], [CALIBRATED, 82]]

    def observe(observations, facts, status):
        return run({"op": "return-coordinate", "frame": chart,
                    "observations": observations, "facts": facts}, status)

    coarse = observe({str(BAND): 47}, [*OLD_CUT, band_fact], "ambiguous")
    if coarse["candidates"] != [200, 201] or coarse["discriminators"] != [CALIBRATED]:
        raise RuntimeError("band measurement lost a possible reply or its distinguishing channel")

    revoked = [f for f in OLD_CUT if f != DST_WARRANT]
    joint = observe(both, [*revoked, band_fact], "missing-facts")
    if sorted(joint["missing_facts"]) != sorted([DST_WARRANT, calibrated_fact]):
        raise RuntimeError("unique observation must identify both missing authorities")
    blocked = observe(both, [*revoked, band_fact, calibrated_fact], "missing-facts")
    if blocked["missing_facts"] != [DST_WARRANT]:
        raise RuntimeError("a newly attested readout cannot restore the revoked old warrant")

    receipt = observe(both, [*OLD_CUT, band_fact, calibrated_fact], "returned")
    if (receipt["reply"], receipt["source_reply"], receipt["value"], receipt["clock_code"]) != (201, 200, 200, 3):
        raise RuntimeError("the old callback did not receive the reply pulled through its original swap")
    return {"dispatch": dispatch["offer"], "archived_proposal": 999, "old_cut_controls": controls,
            "band_only": coarse, "missing_both_authorities": joint["missing_facts"],
            "after_attesting_measurement": blocked["missing_facts"], "return": receipt}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("native", "hol"), default="native")
    args = parser.parse_args()
    print(result_json(coordinate_return(args.backend)))


if __name__ == "__main__":
    main()
