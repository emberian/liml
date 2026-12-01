"""Verify indistinguishability and a least separating donation for a partially filled reply."""
import argparse
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.check import check, load, result_json
from examples.capsule_handoff import expect, members
from runtime.mesh import Mesh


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


def transfer(directory):
    """Send both HOL-exported archives through independent, durable vat processes."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    worlds = (1, 2)
    if any((directory / f"{world}.sqlite").exists() for world in worlds):
        raise ValueError("certificate transfer requires fresh vat journals")
    examples = Path(__file__).resolve().parents[1] / "calculus" / "examples"
    separator = load(examples / "future-separator.json")
    uniform = load(examples / "future-uniform.json")
    premise, held, result = [6, 1, 2], [4, 8, 11], [3, 9, 21]

    with Mesh(members(directory, worlds)) as mesh:
        mesh.invoke(1, {"op": "growth-cut", "version": 0, "facts": [premise]})
        source_pair = expect(mesh.invoke(1, separator), "separator", cut_version=1)
        source_all = expect(mesh.invoke(1, uniform), "uniform", cut_version=1)
        pair = {"op": "verify-hole-future", "archive": source_pair["archive"]}
        all_words = {"op": "verify-hole-future", "archive": source_all["archive"]}
        mesh.invoke(2, {"op": "growth-cut", "version": 0, "facts": [held]})
        stale = expect(mesh.invoke(2, pair), "refused", cut_version=1)
        no_premise = expect(mesh.invoke(2, all_words), "refused", cut_version=1)
        mesh.invoke(2, {"op": "growth-cut", "version": 1, "facts": [held, premise, result]})

    with Mesh(members(directory, worlds)) as reopened:
        target = expect(reopened.invoke(2, all_words), "uniform", cut_version=2)
        donor = expect(reopened.invoke(1, all_words), "uniform", cut_version=1)
        if (target["archive"] != uniform["archive"] or donor["archive"] != uniform["archive"]
                or stale["archive"] != separator["archive"]):
            raise RuntimeError("vat changed the transported claim")
        expected = {"result": {"type": {"ground": [3, 9]}, "value": 21}}
        if (source_all["descriptor"] != {"event": expected, "unpaid": [result]}
                or target["descriptor"] != {"event": expected, "unpaid": []}
                or donor["descriptor"] != source_all["descriptor"]):
            raise RuntimeError("ground result disagrees with the HOL-exported claim")
    return {"donor_pending": donor["descriptor"], "target_paid": target["descriptor"],
            "target_stale_separator": stale["status"], "target_missing_premise": no_premise["status"],
            "cut_versions_after_reopen": [donor["cut_version"], target["cut_version"]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("native", "hol"), default="native")
    parser.add_argument("--transfer", type=Path, metavar="DIRECTORY",
                        help="carry both HOL-exported certificates between two native vats with fresh journals")
    args = parser.parse_args()
    if args.transfer and args.backend != "native":
        parser.error("--transfer runs native vats")
    print(result_json(transfer(args.transfer) if args.transfer else run(args.backend)))
