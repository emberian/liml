"""Carry one measured field through two clock histories and compare their remaining choices."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh


SENDER, RECEIVER = 1, 2
WARRANT = [1, 13, 101]
FACTS = [[0, 13, 100], WARRANT, [2, 13, 202], [3, 13, 203]]
SCHEMA = {"read": {"as": "reading", "type": "Nat", "then": {
    "read": {"as": "choice", "type": "Nat", "then": {
        "if": {"equal": [{"var": "clock"}, {"lit": 5}],
               "then": {"return": {"type": "Nat", "term": {"add": [{"var": "reading"}, {"var": "choice"}]}}},
               "else": {"return": {"type": "Nat", "term": {"var": "reading"}}}}}}}}}
SEPARATOR = {"separator": {"left": [0], "right": [9], "donation": [],
                          "screens": [{"open": {"result": {"type": "Nat", "value": v}}} for v in (47, 56)]}}
# At the first test, child 3 is the false branch. Clock 6 always takes it.
UNIFORM = {"uniform": {"seed": [0], "branches": [3]}}
HISTORIES = ((2, 5, ["swap", "idle"], (40, 41)), (3, 6, ["idle", "swap"], (42, 43)))


def claim(branch, certificate):
    return {"op": "verify-framed-future", "branch": branch, "revision": 1, "arity": 1,
            "slots": [{"var": 0}], "certificate": certificate}


def overlapping_histories(mesh, conversion):
    # At revisions 0 and 2 the visible question is Nat. Feeding back the
    # archive's first two words makes the shorter archive an exact suffix.
    schema = {"return": {"type": "Nat", "term": {"lit": 0}}}
    for _ in range(3):
        schema = {"read": {"type": "Nat", "then": schema}}
    branch = 50
    opening = mesh.invoke(SENDER, {"op": "start-fields", "branch": branch, "conversion": conversion,
                                   "schema": schema})
    before = opening["archive"]
    request = {"op": "verify-framed-future", "branch": branch, "arity": 0, "slots": [],
               "certificate": {"uniform": {"seed": [], "branches": []}}}
    question = {"event": {"field": "Nat"}, "unpaid": []}
    expect(mesh.invoke(SENDER, dict(request, revision=0)), "uniform", descriptor=question)
    for revision, value in enumerate(before[:2]):
        after = mesh.invoke(SENDER, {"op": "supply-field", "branch": branch,
                                     "revision": revision, "value": value})["archive"]
    if len(after) != len(before) + 2 or after[-len(before):] != before:
        raise ValueError("the two prefixes should have strictly overlapping encodings")
    newer = expect(mesh.invoke(SENDER, dict(request, revision=2)), "uniform", descriptor=question)
    donor = {"op": "verify-framed-future", "branch": branch, "archive": newer["archive"]}
    expect(mesh.invoke(SENDER, dict(donor, revision=2)), "uniform", descriptor=question)
    refused = expect(mesh.invoke(SENDER, dict(donor, revision=0)), "frame-mismatch", mismatch={
        "offset": 1, "expected": 0, "actual": 2, "expected_length": len(before), "actual_length": len(after)})
    return {"question": question["event"], "revisions": [0, 2], "mismatch": refused["mismatch"]}


def capture(directory):
    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / f"{w}.sqlite").exists() for w in (SENDER, RECEIVER)):
        raise ValueError("capture needs two fresh vat journals")
    request = load(ROOT / "calculus/examples/grow-request.json")
    request.pop("facts")
    request.update(old=[{"case": case, "clock": word, "term": {"lit": 0}} for case, _, word, _ in HISTORIES],
                   fresh=[], donors=[], seams=[], select={"old": 2}, reply=999)
    offers = [[13, 0, 1, clock, 100, 101] for _, clock, _, _ in HISTORIES]
    outputs, source_claims = [], []
    with Mesh(members(directory, (SENDER, RECEIVER))) as mesh:
        for world in (SENDER, RECEIVER):
            mesh.invoke(world, {"op": "growth-cut", "version": 0, "facts": FACTS})
        mesh.invoke(RECEIVER, {"op": "start-conversion", "branch": 10, "count": 1, "request": request})
        mesh.invoke(RECEIVER, {"op": "publish-conversion-replies", "root": 80,
                               "replies": [{"offer": offer, "reply": 203} for offer in offers]})
        mesh.invoke(RECEIVER, {"op": "publish-capsule-replies", "root": 81, "facts": [[71, 47, 0]]})
        mesh.invoke(SENDER, {"op": "capsule-cut", "version": 0, "grants": [], "facts": [],
                             "pins": [{"key": 71, "world": RECEIVER, "root": 81}]})
        sensor = [{"ask": {"key": 71, "cases": [], "default": 1}}, {"return": {"bias": 0, "reply": 1, "clock": 0}}]
        mesh.invoke(SENDER, {"op": "start-capsule", "branch": 9, "program": sensor})
        measurement = expect(mesh.advance(SENDER, 9), "value", value=47, prefix=[[71, 47, 0]])
        for case, clock, word, children in HISTORIES:
            conversion, fields_branch, root = 20 + case, 30 + case, 90 + case
            mesh.carry_conversion(RECEIVER, 10, 70, SENDER, conversion, select={"old": case},
                                  reply_provider={"world": RECEIVER, "root": 80})
            flight = expect(mesh.advance(SENDER, conversion), "returned", port=1, value=0, clock_code=clock,
                            source_warrant=100, warrant=101, source_reply=202, reply=203)
            mesh.invoke(SENDER, {"op": "start-fields", "branch": fields_branch, "conversion": conversion,
                                 "schema": SCHEMA})
            expect(mesh.invoke(SENDER, {"op": "supply-field", "branch": fields_branch, "revision": 0,
                                       "from_capsule": 9}), "awaiting-field", received_fields=[47])
            certificate, status = (SEPARATOR, "separator") if clock == 5 else (UNIFORM, "uniform")
            src = expect(mesh.invoke(SENDER, claim(fields_branch, certificate)), status)
            portable = {"op": "verify-framed-future", "archive": src["archive"]}
            # The recipient can verify the claim before it has a branch for this flight.
            expect(mesh.invoke(RECEIVER, portable), status, archive=src["archive"])
            source_claims.append(portable)
            for child in children:
                expect(mesh.carry_fields(SENDER, fields_branch, root, RECEIVER, child), "installed", revision=1)
            local = expect(mesh.invoke(RECEIVER, claim(children[0], certificate)), status)
            if local["archive"] != src["archive"]:
                raise ValueError("moving the open reply changed its certificate")
            outputs.append({"clock": flight["clock_code"], "word": word, "offer": flight["ticket"]["offer"],
                            "reply": flight["reply"], "children": list(children), "certificate": src["status"]})
        # Both donor claims are valid here; both look like Nat 47 for choice zero.
        # A recipient requesting a particular branch must also check the carried frame.
        for index, ((_, _, _, children), row) in enumerate(zip(HISTORIES, outputs)):
            pin = {"world": RECEIVER, "branch": children[0], "revision": 1}
            address = {"branch": children[0], "revision": 1}
            expect(mesh.invoke(RECEIVER, dict(source_claims[index], **address)), row["certificate"], pin=pin)
            other = source_claims[1 - index]
            expect(mesh.invoke(RECEIVER, other), outputs[1 - index]["certificate"])
            other_child = outputs[1 - index]["children"][0]
            local_frame = mesh.invoke(RECEIVER, {"op": "inspect", "branch": children[0]})["archive"]
            donor_frame = mesh.invoke(RECEIVER, {"op": "inspect", "branch": other_child})["archive"]
            offset = next(i for i, (a, b) in enumerate(zip(local_frame, donor_frame)) if a != b)
            difference = {"offset": offset, "expected": row["clock"], "actual": outputs[1 - index]["clock"],
                          "expected_length": len(local_frame), "actual_length": len(donor_frame)}
            refused = expect(mesh.invoke(RECEIVER, dict(other, **address)), "frame-mismatch", accepted=False,
                             pin=pin, archive=other["archive"], mismatch=difference)
            row["crossed_donor"] = {"status": refused["status"], "mismatch": refused["mismatch"]}
        mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 1, "facts": [f for f in FACTS if f != WARRANT]})
        for (_, clock, _, children), row, portable in zip(HISTORIES, outputs, source_claims):
            certificate = SEPARATOR if clock == 5 else UNIFORM
            blocked = expect(mesh.invoke(RECEIVER, claim(children[0], certificate)), "conversion-blocked")
            expect(blocked["cause"], "missing-facts", missing_facts=[WARRANT])
            row["revoked"] = blocked["cause"]["missing_facts"]
            expect(mesh.invoke(RECEIVER, portable), "conversion-blocked", cause=blocked["cause"], archive=blocked["archive"])
            donor = expect(mesh.invoke(SENDER, portable), row["certificate"], cut_version=1)
            row["source_during_revocation"] = donor["status"]
        overlap = overlapping_histories(mesh, conversion)
    return {"sensor": {"issuer": RECEIVER, "root": 81, "value": measurement["value"]},
            "histories": outputs, "overlapping_histories": overlap}


def resume(directory):
    if not (directory / f"{RECEIVER}.sqlite").is_file():
        raise ValueError("receiver's journal is required")
    outcomes = []
    with Mesh(members(directory, (RECEIVER,))) as mesh:
        cut = mesh.invoke(RECEIVER, {"op": "growth-cut"})
        if WARRANT not in cut["facts"]:
            mesh.invoke(RECEIVER, {"op": "growth-cut", "version": cut["version"], "facts": [*cut["facts"], WARRANT]})
        for _, clock, _, children in HISTORIES:
            good, bad, status = (SEPARATOR, UNIFORM, "separator") if clock == 5 else (UNIFORM, SEPARATOR, "uniform")
            checked = expect(mesh.invoke(RECEIVER, claim(children[0], good)), status,
                             pin={"world": RECEIVER, "branch": children[0], "revision": 1})
            rejected = expect(mesh.invoke(RECEIVER, claim(children[0], bad)), "refused")
            expected = (47, 56) if clock == 5 else (47, 47)
            actual = []
            for child, choice, value in zip(children, (0, 9), expected):
                output = expect(mesh.invoke(RECEIVER, {"op": "supply-field", "branch": child,
                                                      "revision": 1, "value": choice}),
                                "returned", received_fields=[47, choice], value=value)
                actual.append(output["value"])
            # Reverify the same open revision after these branches have both returned.
            archived = expect(mesh.invoke(RECEIVER, claim(children[0], good)), status)
            if archived["archive"] != checked["archive"]:
                raise ValueError("settlement changed the original open future")
            portable = expect(mesh.invoke(RECEIVER, {"op": "verify-framed-future", "archive": checked["archive"]}), status)
            row = {"clock": clock, "certificate": portable["status"], "opposite_claim": rejected["status"],
                   "choices": [0, 9], "results": actual}
            if clock == 6:
                expect(portable, "uniform", descriptor={"unpaid": [], "event": {"result": {"type": "Nat", "value": 47}}})
                row["descriptor"] = portable["descriptor"]
            outcomes.append(row)
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--capture", type=Path, help="send both clock histories and withdraw their common warrant")
    group.add_argument("--resume", type=Path, help="reopen the receiver, restore the warrant and supply both choices")
    group.add_argument("--directory", type=Path, help="run both phases and retain the journals")
    args = parser.parse_args()
    if args.capture:
        result = capture(args.capture)
    elif args.resume:
        result = resume(args.resume)
    elif args.directory:
        result = {"capture": capture(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            result = {"capture": capture(Path(tmp)), "resume": resume(Path(tmp))}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
