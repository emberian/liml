"""Verify indistinguishability and a least separating donation for a partially filled reply."""
import argparse
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.check import check, result_json


def request(certificate, result):
    schema = {"read": {"type": {"ground": [{"lit": 3}, {"lit": 7}]}, "then": {
        "read": {"as": "choice", "type": "Nat", "then": {
            "return": {"type": "Nat", "term": result}}}}}}
    return {"op": "verify-hole-future", "arity": 1, "context": [], "locals": [],
            "schema": schema, "slots": [{"lit": 11}, {"var": 0}], "certificate": certificate}


def run(backend="native"):
    fact = [3, 7, 11]
    split = request({"separator": {"left": [0], "right": [9], "donation": [fact],
                    "screens": [{"open": {"result": {"type": "Nat", "value": n}}} for n in (0, 9)]}},
                    {"var": "choice"})
    uniform = request({"uniform": {"seed": [0], "branches": []}}, {"lit": 7})
    separator = check(split, backend=backend)
    invariant = check(uniform, backend=backend)
    if not separator["accepted"] or not invariant["accepted"]:
        raise RuntimeError("worker rejected the dependent reply certificates")
    receiving = {"op": "verify-hole-future", "facts": [fact]}
    return {"separator": separator, "uniform": invariant,
            "uniform_after_donation": check(dict(receiving, archive=invariant["archive"]), backend=backend),
            "separator_after_donation": check(dict(receiving, archive=separator["archive"]), backend=backend)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("native", "hol"), default="native")
    print(result_json(run(parser.parse_args().backend)))
