"""Carry one dependent field to a new flight, then answer its next question."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import check, load, result_json


WARRANTS = [[0, 13, 100], [1, 13, 101]]
HISTORICAL = [*WARRANTS, [2, 13, 200], [3, 13, 201]]
CURRENT = [[0, 13, 100], [2, 13, 200], [60, 4, 4]]


def schema(first, next_root, index):
    second = {"ground": [{"lit": next_root}, {"var": index}]}
    return {"read": {"as": "reading", "type": first, "then": {
        "read": {"as": "witness", "type": second, "then": {
            "return": {"type": second, "term": {"var": "witness"}}}}}}}


def field_regraft(backend="native"):
    def run(doc, status):
        result = check(doc, backend=backend)
        if result["status"] != status:
            raise RuntimeError(f"expected {status}, got {result_json(result)}")
        return result

    def issue(clock):
        doc = load(ROOT / "calculus/examples/capture-conversion.json")
        doc["request"]["old"][0]["clock"] = clock
        captured = run(doc, "captured")
        return run({"op": "issue-conversion", "frame": captured["frame"], "facts": WARRANTS}, "issued")

    old_flight = issue(["swap"])
    old = run({"op": "receive-fields", "issued": old_flight["issued"], "reply": 201,
               "schema": schema("Nat", 51, "reading"), "extra": [17], "facts": HISTORICAL}, "awaiting-field")
    if old["address"] != ["ground", 51, 17]:
        raise RuntimeError("the old continuation should be waiting at (51, 17)")

    new_flight = issue(["idle", "idle"])
    target = {"issued": new_flight["issued"], "reply": 200,
              "schema": schema({"ground": [{"lit": 60}, {"var": "clock"}]}, 61, "clock")}
    # Row 0 holds [old value, field index]. Row 2 is the new receipt:
    # its slot 4 holds the new flight’s clock.
    move = {"if": [{"field": [0, 0]}, {"const": 17}, {"field": [2, 4]}, "fail"]}
    request = {"op": "regraft-fields", "archive": old["archive"],
               "historical_facts": HISTORICAL, "facts": CURRENT,
               "target": target, "transport": move}
    debt = run(dict(request, facts=CURRENT[:-1]), "missing-facts")
    if debt["shore"] != "target" or debt["missing_facts"] != [[60, 4, 4]]:
        raise RuntimeError("the new flight must admit the mapped reading at its new address")
    parked = run(request, "awaiting-field")
    if parked["mapped_fields"] != [4] or parked["address"] != ["ground", 61, 4]:
        raise RuntimeError("the carried field did not advance the destination protocol")
    answer = run({"op": "receive-fields", "archive": parked["archive"], "extra": [219],
                  "facts": [*CURRENT, [61, 4, 219]]}, "returned")
    if answer["value"] != 219 or answer["received_fields"] != [4, 219]:
        raise RuntimeError("the destination did not resume from the regrafted prefix")
    return {"old_offer": old_flight["offer"], "new_offer": new_flight["offer"],
            "old_prefix": old["received_fields"], "old_address": old["address"],
            "target_obligations": debt["missing_facts"], "mapped_prefix": parked["mapped_fields"],
            "new_address": parked["address"], "returned": answer}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("native", "hol"), default="native")
    print(result_json(field_regraft(parser.parse_args().backend)))


if __name__ == "__main__":
    main()
