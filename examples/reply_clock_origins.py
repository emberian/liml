"""Run one archived reply under two supplied clock origins using the released workers."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus import circle_transport as circle
from calculus.check import check, load
from examples.capsule_handoff import expect
from runtime import json_words
from runtime.language import NativeKernel


def read(name, ty, then):
    return {"read": {"as": name, "type": ty, "then": then}}


def confirm(ty):
    return read("witness", ty, {"return": {"type": ty, "term": {"var": "witness"}}})


# nre_source and nwd_source in ordinary receive-fields notation.
AT_READING = {"ground": [{"lit": 13}, {"add": [{"var": "reading"}, {"lit": 3}]}]}
EVIDENCE = read("reading", "Nat", read("first", AT_READING, confirm(AT_READING)))
WINDING = read("sign", "Nat", read("index", "Nat", {"if": {
    "equal": [{"var": "sign"}, {"lit": 0}],
    "then": confirm({"ground": [{"lit": 13}, {"var": "index"}]}),
    "else": confirm({"ground": [{"lit": 14}, {"var": "index"}]})}}))


def relative_degree(origin, destination):
    worker = ROOT / "cake/circleTransportWorker"
    inverse = circle.check({"op": "reverse", "path": origin}, worker)["path"]
    joined = circle.check({"op": "join", "left": destination, "right": inverse}, worker)["path"]
    raw = NativeKernel(worker).packet(circle.packet({"op": "degree", "path": joined}))
    # A negative signed word carries the predecessor of its absolute value.
    # Only the display decodes it. Opcode 32 receives the original payload.
    degree = circle.verdict("degree", raw)["degree"]
    return degree, raw[1:]


def compare(origins, destination):
    vat = NativeKernel(ROOT / "cake/vat-worker")

    def turn(doc, status, **expected):
        return expect(check(doc, kernel=vat), status, **expected)

    request = load(ROOT / "calculus/examples/grow-request.json")
    facts = request.pop("facts") + [[2, 13, 202], [3, 13, 203]]
    request.update(fresh=[], seams=[], select={"old": 2})
    request["old"][0]["term"] = {"add": [{"var": 2}, {"lit": 10}]}
    cut = turn({"op": "capture-conversion", "count": 1, "request": request, "facts": facts}, "captured")
    flight = turn({"op": "issue-conversion", "frame": cut["frame"], "facts": facts},
                  "issued", offer=[13, 0, 1, 3, 100, 101])
    opening = {"op": "receive-fields", "issued": flight["issued"], "reply": 203}
    events = [47, 88, 88]
    first_grant = [13, 50, 88]
    evidence_cut = [*facts, first_grant]
    evidence = turn(dict(opening, schema=EVIDENCE, facts=evidence_cut, extra=events),
                    "returned", received_fields=events, address=["ground", 13, 50], value=88)
    initial = turn(dict(opening, schema=WINDING, facts=facts), "awaiting-field", address=["nat"])
    results = []
    for origin in origins:
        degree, payload = relative_degree(origin, destination)
        expected = ["ground", 13 if degree >= 0 else 14, payload[1]]
        waiting = turn({"op": "receive-fields", "archive": initial["archive"], "facts": facts, "extra": payload},
                       "awaiting-field", address=expected, received_fields=payload, receipt=evidence["receipt"])
        row = [*waiting["address"][1:], evidence["value"]]
        returning = {"op": "receive-fields", "archive": waiting["archive"], "extra": [evidence["value"]]}
        # Both orientations first present the same grant that paid the original reply.
        if row == first_grant:
            inherited = turn(dict(returning, facts=evidence_cut), "returned", value=evidence["value"])
        else:
            inherited = turn(dict(returning, facts=evidence_cut), "missing-facts", missing_facts=[row])
        granted = turn(dict(returning, facts=[*facts, row]), "returned", address=expected,
                       received_fields=[*payload, evidence["value"]], receipt=evidence["receipt"],
                       value=evidence["value"])
        revoked = turn(dict(returning, facts=facts), "missing-facts", missing_facts=[row])
        retry = turn(dict(returning, facts=[*facts, row]), "returned")
        if retry != granted:
            raise ValueError("restoring the selected row changed the returned receipt")
        results.append({"origin": origin, "degree": degree, "fields": payload, "next": waiting["address"],
                        "at_first_cut": inherited["status"], "withdrawn": revoked["missing_facts"],
                        "restored": retry["value"]})
    same_degree = results[0]["degree"] == results[1]["degree"]
    if (results[0]["next"] == results[1]["next"]) != same_degree:
        raise ValueError("the follow-up questions do not distinguish the two winding degrees")
    return {"flight": flight["offer"], "events": events, "first_address": evidence["address"],
            "first_value": evidence["value"], "destination": destination, "origins": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, nargs="*", default=[-50], metavar="TURN",
                        help="first origin path (default: -50)")
    parser.add_argument("--second", type=int, nargs="*", default=[51], metavar="TURN",
                        help="second origin path (default: 51)")
    parser.add_argument("--destination", type=int, nargs="*", default=[2, -2], metavar="TURN",
                        help="common destination path (default: 2 -2)")
    args = parser.parse_args()
    try:
        result = compare([args.first, args.second], args.destination)
    except (ValueError, RuntimeError, OSError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
