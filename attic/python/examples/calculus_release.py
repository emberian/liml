"""Resume one checked resident after two routes to the same arrival.

The answer table is a trusted immutable vat input. --candle additionally has each
provider prove its slice, composes the two theorems and replays the result.
The last operation asks the live grant's owner for a decision about a write.
"""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import hol_reply, load, packet
from runtime.foliation import common_witness, transport_mask
from runtime.language import NativeKernel

SOURCE = ROOT / "calculus/examples/growing-cut-release.json"
ANSWER_TABLE = {(8, 81, 5, 0): 23, (8, 81, 5, 1): 29}
OFFERS = {0: [23, 29], 2: [23, 29]}
HOME, DESTINATION = 1, 2


def success(kernel, words):
    reply = kernel.packet(words)
    if reply[:1] != [1]:
        raise ValueError(f"worker rejected command {words[0]} with {reply}")
    return reply[1:]


def cases(kernel, run):
    return [[address, OFFERS[address]] for address in success(kernel, [0, 0, HOME, *run])]


def capture(kernel, typed, quote, run):
    # Issuance builds the trail backwards from the destination. Settlement
    # checks it against this run before the first-slot instruction can read it.
    trail = success(kernel, [1, 0, HOME, DESTINATION, *run])
    query, = success(kernel, [5, 0, HOME, 1, 9, *run, 9, *trail])
    question = [4, 6, 0, 8, 81, 5, query]
    # Each run is a fork of the same suspended request. Its owner receives
    # exactly one statement, looked up in the provider's immutable table.
    address = tuple(question[3:])
    row = [*question, ANSWER_TABLE[address]]
    if not kernel.admits(question, row):
        raise ValueError("reply does not match this run's pending request")
    fact = [row[4], row[6], row[7]]
    result_type = {"ground": [{"lit": row[4]}, {"lit": query}]}
    install = {"op": "instantiate", "facts": [fact], "context": [], "quote": quote,
               "arguments": [{"known": fact}, {"lit": query}], "type": result_type}
    if typed(packet(install)) != [1]:
        raise ValueError("worker refused the dependent reply")
    result = typed(packet({**install, "op": "run"}))
    if len(result) != 2 or result[0] != 1:
        raise ValueError("worker refused to execute the closed resident")
    value = result[1]
    if value != kernel.evaluate([row], [1, 0, 7]):
        raise ValueError("resident and row projection disagree on the release key")
    archive, target = cases(kernel, run[1:]), cases(kernel, run)
    if common_witness(kernel, value, run[1:], run[1:], archive):
        raise ValueError("origin has no witness for its cases")
    mask = transport_mask(kernel, value, archive, target)
    missing = [case for case, covered in zip(target, mask) if not covered]
    return {"scope": run, "type": result_type, "key": value, "query": query,
            "origin_cases": archive, "current_cases": target, "residual": missing}


def provider(scope, members, witness, *, candle=False):
    """Answer the requested case IDs using the provider's own offer table."""
    claim = {"scope": scope, "cases": [[member, OFFERS[member]] for member in members]}
    evidence = {"claim": claim, "witness": witness}
    if candle:
        from candle.common import prove
        evidence["proof"] = prove(scope, claim["cases"], witness)
    return evidence


def fill(kernel, saved, donor, *, archive_receipt=None):
    run, w = saved["scope"], saved["key"]
    archive, target, missing = saved["origin_cases"], saved["current_cases"], saved["residual"]
    if donor is None:
        fresh = []
    else:
        claim = donor["claim"]
        if donor["witness"] != w or common_witness(kernel, w, claim["scope"], run, claim["cases"]):
            return {"state": "refused-donor"}
        fresh = claim["cases"]
    mask = transport_mask(kernel, w, [*archive, *fresh], target)
    uncovered = [member for (member, _), covered in zip(target, mask) if not covered]
    if uncovered:
        return {"state": "await", "requested": uncovered}
    proof = None
    if archive_receipt is not None:
        from candle import common, transport
        if archive_receipt["claim"] != {"scope": run[1:], "cases": archive}:
            raise ValueError("wrong historical claim")
        origins = [archive_receipt, donor] if missing else [archive_receipt]
        sources = [{"claim": receipt["claim"], "proof": receipt["proof"]} for receipt in origins]
        projection = transport.compose({"scope": run, "cases": target}, w, sources)
        proof = common.verify(run, target, w, projection)
    if common_witness(kernel, w, run, run, target):
        return {"state": "refused-current"}
    return {"state": "filled", **({"candle_event": proof} if proof else {})}


def regraft(kernel, saved, fill_result, active):
    w = saved["key"]
    ready = fill_result["state"] == "filled"
    stamp = [8, 4, w, 1]
    current = [8, 4, w, 1 if active else 2]
    code, = success(kernel, [11, *stamp, *current, int(active), 0, 0, int(ready)])
    return {"state": ["admitted", "wrong-grant", "revoked", "stale-version", "unready"][code],
            "object": w, **({"candle_event": fill_result["candle_event"]}
                             if "candle_event" in fill_result else {})}


def exercise(kernel, typed, *, candle=False):
    source = load(SOURCE)
    if typed(packet(source)) != [1]:
        raise ValueError("worker refused the open quotation")
    quote = {field: source[field] for field in ("context", "term", "type")}
    reports = []
    routes = [[2, 0, 1], [2, 1, 0]]
    for run, other_run in zip(routes, reversed(routes)):
        saved = capture(kernel, typed, quote, run)
        historical = provider(run[1:], [member for member, _ in saved["origin_cases"]],
                              saved["key"], candle=candle)
        residual = provider(run, [member for member, _ in saved["residual"]],
                            saved["key"], candle=candle)
        wrong_cut = provider(other_run, [member for member, _ in saved["residual"]],
                             saved["key"], candle=candle)
        filled = fill(kernel, saved, residual, archive_receipt=historical if candle else None)
        reports.append({**saved, "pending": fill(kernel, saved, None),
                        "origin_only": fill(kernel, saved, historical),
                        "other_route": fill(kernel, saved, wrong_cut),
                        "revoked": regraft(kernel, saved, filled, active=False),
                        "current": regraft(kernel, saved, filled, active=True)})
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hol-types", action="store_true",
                        help="run typing packets in HOL4 and every other instruction in CakeML")
    parser.add_argument("--candle", action="store_true", help="replay transport in the Candle backend")
    args = parser.parse_args()
    kernel = NativeKernel()
    typed = hol_reply if args.hol_types else kernel.packet
    print(json.dumps(exercise(kernel, typed, candle=args.candle), indent=2))


if __name__ == "__main__":
    main()
