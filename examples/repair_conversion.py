"""Repair a converted request at its receiving vat with an addressed Candle proof."""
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


SOURCE, RECEIVER, DONOR, VISITOR = 1, 2, 3, 4
ORIGINAL, CHILD, GROWN, COVERED, ARCHIVE = 10, 20, 21, 22, 70
CALLBACKS, REPLIES, INVENTORY = 80, 81, 82
PROOF_ROOT, PROJECTED_ROOT = 55, 56
GROUND = [9, 77, 501]
WARRANT = [1, 13, 101]
OFFER = [13, 0, 1, 3, 100, 101]
FIXTURES = ROOT / "calculus" / "examples"


def install(mesh, world, issue, branch=CHILD):
    mesh.carry_conversion(SOURCE, ORIGINAL, ARCHIVE, world, branch, select=issue["select"],
                          extension={k: issue["extension"][k] for k in ("fresh", "seams")},
                          providers=[{"case": 3, "world": SOURCE, "root": CALLBACKS}],
                          reply_provider={"world": SOURCE, "root": REPLIES})


def prepare(mesh):
    capture = load(FIXTURES / "capture-conversion.json")
    issue = load(FIXTURES / "issue-conversion.json")
    returning = load(FIXTURES / "return-conversion.json")
    facts = returning["facts"]
    # Source's old arm returns its reply. Fresh case 3 adds a let-bound
    # proof from root 9, then returns the same reply beneath that binder.
    mesh.invoke(SOURCE, {"op": "growth-cut", "version": 0, "facts": facts})
    archived = expect(mesh.invoke(SOURCE, {"op": "start-conversion", "branch": ORIGINAL,
                                          "count": capture["count"], "request": capture["request"]}),
                      "captured", count=1, checked=[1])
    mesh.invoke(SOURCE, {"op": "publish-callbacks", "root": CALLBACKS,
                         "callbacks": issue["extension"]["donors"]})
    mesh.invoke(SOURCE, {"op": "publish-conversion-replies", "root": REPLIES,
                         "replies": [{"offer": OFFER, "reply": returning["reply"]}]})
    mesh.invoke(DONOR, {"op": "publish-witnesses", "root": INVENTORY, "candidates": [101, 501]})
    mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 0, "facts": [r for r in facts if r != WARRANT]})
    install(mesh, RECEIVER, issue)
    mesh.invoke(RECEIVER, {"op": "set-conversion-proof-rule", "branch": CHILD,
                           "root": GROUND[0], "key": GROUND[1], "provider": {"world": DONOR, "root": INVENTORY},
                           "cases": [[11, [101, 501]], [12, [501]]]})

    # The donor knows 101, but the receiver has given it authority only
    # for (9,77). It cannot supply a warrant for (1,13).
    callback = mesh.send_callback(RECEIVER, CHILD)
    blocked = expect(mesh.receive_callback(callback), "missing-facts", missing_facts=[WARRANT])
    if blocked["op"] == "ask-fact":
        raise ValueError("the receiver delegated its missing warrant to the proof donor")
    mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 1, "facts": facts})
    issued = expect(mesh.invoke(RECEIVER, {"op": "tick", "branch": CHILD}), "issued", offer=OFFER)
    reply = mesh.send_conversion_reply(RECEIVER, CHILD)

    # Issue used cut 2. The actual reply arrives under cut 3, where all
    # four endpoint tickets still hold and the callback's embedded proof is missing.
    current = [r for r in facts if r != GROUND]
    mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 2, "facts": current})
    parked = mesh.receive_conversion_reply(reply)
    if (parked["op"] != "ask-fact" or parked["question"]["candidate"] != GROUND[2]
            or parked["missing_facts"] != [GROUND]):
        raise ValueError(f"expected the callback to request ground fact {GROUND}, received {parked}")
    ticket = mesh.send_conversion_fact(RECEIVER, CHILD)
    if ticket["world"] != DONOR:
        raise ValueError("proof request went to another vat")
    return dict(checked=archived["checked"], missing_warrant=blocked["missing_facts"],
                offer=issued["offer"], cut=current, proof_ticket=ticket)


def finish(mesh, parked):
    # The producer has already answered. Advancing the owner cut while
    # retaining the relevant endpoint tickets gives the old proof a stale scope.
    cut = mesh.invoke(RECEIVER, {"op": "growth-cut", "version": 3, "facts": [*parked["cut"], [8, 90, 17]]})
    stale = expect(mesh.receive_conversion_fact(parked["proof_ticket"]), "stale")
    question = mesh.invoke(RECEIVER, {"op": "tick", "branch": CHILD})
    if question["op"] != "ask-fact" or question["question"]["slot"] == parked["proof_ticket"]["slot"]:
        raise ValueError("the renewed proof was not addressed to a fresh question")
    ticket = mesh.send_conversion_fact(RECEIVER, CHILD)
    admitted = expect(mesh.receive_conversion_fact(ticket), "admitted")
    result = expect(mesh.invoke(RECEIVER, {"op": "tick", "branch": CHILD}), "returned",
                    key=13, clock_code=3, source_warrant=100, warrant=101,
                    source_reply=202, reply=203, value=202)
    if result.get("fact_proofs") != [admitted] or not admitted["event_sha256"]:
        raise ValueError("the returned value lacks the receiving vat's Candle proof receipt")
    verified = mesh.invoke(RECEIVER, {"op": "growth-cut"})
    if cut != verified or GROUND in verified["facts"]:
        raise ValueError("an admitted branch-local proof modified the recipient's fact cut")
    return {"checked_key_prefix": parked["checked"], "missing_warrant": parked["missing_warrant"],
            "issued_offer": parked["offer"], "first_slot": parked["proof_ticket"]["slot"],
            "first_proof": stale["status"], "renewed_slot": ticket["slot"],
            "renewed_proof": admitted["status"], "event_sha256": admitted["event_sha256"],
            "discharged_fact": admitted["fact"], "cut_version": verified["version"],
            "observed_clock": result["clock_code"], "actual_reply": result["reply"],
            "pulled_back_reply": result["source_reply"], "returned_value": result["value"]}


def park_relay(mesh):
    """Acquire the same callback and actual reply while the original source is online."""
    facts = load(FIXTURES / "return-conversion.json")["facts"]
    issue = load(FIXTURES / "issue-conversion.json")
    mesh.invoke(VISITOR, {"op": "growth-cut", "version": 0, "facts": facts})
    tickets = []
    for branch in (CHILD, GROWN, COVERED):
        install(mesh, VISITOR, issue, branch)
        expect(mesh.receive_callback(mesh.send_callback(VISITOR, branch)), "issued", offer=OFFER)
        tickets.append(mesh.send_conversion_reply(VISITOR, branch))
    mesh.invoke(VISITOR, {"op": "growth-cut", "version": 1, "facts": [r for r in facts if r != GROUND]})
    for ticket in tickets:
        expect(mesh.receive_conversion_reply(ticket), "missing-facts", missing_facts=[GROUND])


def finish_relay(mesh, admission):
    mesh.invoke(RECEIVER, {"op": "publish-conversion-proofs", "root": PROOF_ROOT,
                           "sources": [[CHILD, admission["renewed_slot"]]]})
    rule = {"op": "set-conversion-proof-rule", "branch": CHILD,
            "root": GROUND[0], "key": GROUND[1], "provider": {"world": RECEIVER, "root": PROOF_ROOT}}
    # A new case can admit the same value and still be missing from the
    # published theorem. The fourth vat remains parked at its own cut.
    mesh.invoke(VISITOR, dict(rule, cases=[[12, [501]], [13, [501]]]))
    uncovered = expect(mesh.receive_conversion_fact(mesh.send_conversion_fact(VISITOR, CHILD)), "unavailable")
    pending = expect(mesh.invoke(VISITOR, {"op": "tick", "branch": CHILD}),
                     "missing-facts", missing_facts=[GROUND])
    if pending["op"] == "ask-fact" or uncovered["event_sha256"] is not None:
        raise ValueError("the published theorem appeared to cover a new case")
    # The visitor now chooses to ask only for case 12 of the old theorem.
    mesh.invoke(VISITOR, dict(rule, cases=[[12, [501]]]))
    ticket = mesh.send_conversion_fact(VISITOR, CHILD)
    derived = expect(mesh.receive_conversion_fact(ticket), "admitted", fact=GROUND)
    result = expect(mesh.invoke(VISITOR, {"op": "tick", "branch": CHILD}), "returned",
                    source_reply=202, value=202, fact_proofs=[derived])
    state = mesh.invoke(VISITOR, {"op": "inspect", "branch": CHILD})
    offer, = (x for x in state["fact_offers"] if x["question"]["slot"] == ticket["slot"])
    proof = offer["reply"]["proof"]
    if proof["profile"] != "common-transport-v1":
        raise ValueError("the relay returned a fresh witness instead of a projection of the published theorem")
    source, target = proof["nodes"]
    if (source["event_sha256"] != admission["event_sha256"] or target["from"] != [[0, 1]]
            or target["claim"] != offer["question"]["claim"] or target["event_sha256"] != derived["event_sha256"]):
        raise ValueError("the relayed proof did not link the earlier theorem to the visitor's current case")
    return {"admitted_slot": derived["slot"], "uncovered_case_13": uncovered["status"], "profile": proof["profile"],
            "source_event": source["event_sha256"],
            "target_event": target["event_sha256"], "projected_case": target["claim"]["cases"][0][0],
            "returned_value": result["value"]}


def finish_growth(mesh, projected):
    """Keep both cases in force and send just the missing row to the donor."""
    publication = mesh.invoke(VISITOR, {"op": "publish-conversion-proofs", "root": PROJECTED_ROOT,
                                        "sources": [[CHILD, projected["admitted_slot"]]]})
    if publication["events"] != [projected["target_event"]]:
        raise ValueError("the new branch pinned a different premise")
    before = mesh.invoke(VISITOR, {"op": "growth-cut"})
    cases = [[12, [501]], [13, [501]]]
    rule = mesh.invoke(VISITOR, {"op": "set-conversion-proof-rule", "branch": GROWN,
                                 "root": GROUND[0], "key": GROUND[1], "cases": cases,
                                 "provider": {"world": DONOR, "root": INVENTORY}, "premise_root": PROJECTED_ROOT})
    need = mesh.invoke(VISITOR, {"op": "tick", "branch": GROWN})
    question = need["question"]
    if need["op"] != "ask-fact" or question["claim"]["cases"] != [cases[1]] or question["world"] != DONOR:
        raise ValueError("the residual request must ask the donor for case 13 alone")
    ticket = mesh.send_conversion_fact(VISITOR, GROWN)
    receipt = expect(mesh.receive_conversion_fact(ticket), "admitted", fact=GROUND,
                     proof_profile="common-transport-v1")
    result = expect(mesh.invoke(VISITOR, {"op": "tick", "branch": GROWN}), "returned",
                    clock_code=3, source_reply=202, value=202, fact_proofs=[receipt])
    state = mesh.invoke(VISITOR, {"op": "inspect", "branch": GROWN})
    if state["fact_rules"] != [rule] or rule["cases"] != cases:
        raise ValueError("the final return changed the two-case obligation")
    if mesh.invoke(VISITOR, {"op": "growth-cut"}) != before or GROUND in before["facts"]:
        raise ValueError("the repair changed the visitor's authority cut")
    item, = (offer for offer in state["fact_offers"] if offer["question"] == question)
    leaf = item["reply"]["proof"]
    final = item["admission_proof"]
    nodes = final["nodes"]
    target = nodes[-1]
    sources = []
    for node_index, row_index in target["from"]:
        source = nodes[node_index]
        sources.append((source["claim"]["cases"][row_index], source["event_sha256"]))
    if (leaf["profile"] != "common-witness-v1" or target["claim"] != item["target"]
            or target["claim"]["cases"] != cases
            or sources != [(cases[0], projected["target_event"]), (cases[1], leaf["event_sha256"])]
            or final["event_sha256"] != receipt["event_sha256"]):
        raise ValueError("the final proof omitted an old or new case")
    return {"required_cases": [row[0] for row in cases], "requested_cases": [r[0] for r in question["claim"]["cases"]],
            "old_event": projected["target_event"], "new_event": leaf["event_sha256"],
            "combined_event": receipt["event_sha256"], "cut_version": before["version"],
            "returned_value": result["value"]}


def finish_offline(mesh):
    """Rebase an entirely covered obligation with just the receiving vat online."""
    mesh.invoke(VISITOR, {"op": "set-conversion-proof-rule", "branch": COVERED,
                          "root": GROUND[0], "key": GROUND[1], "cases": [[12, [501]]],
                          "provider": {"world": DONOR, "root": INVENTORY}, "premise_root": PROJECTED_ROOT})
    local = expect(mesh.invoke(VISITOR, {"op": "tick", "branch": COVERED}), "admitted",
                   fact=GROUND, proof_profile="common-transport-v1")
    result = expect(mesh.invoke(VISITOR, {"op": "tick", "branch": COVERED}), "returned",
                    source_reply=202, value=202, fact_proofs=[local])
    state = mesh.invoke(VISITOR, {"op": "inspect", "branch": COVERED})
    fill, = state["fact_offers"]
    if fill["question"]["claim"]["cases"] or any(e["op"] == "ask-fact" for e in state["events"]):
        raise ValueError("an entirely covered branch issued a remote proof request")
    return {"requested_cases": [], "local_event": local["event_sha256"], "returned_value": result["value"]}


def run(directory):
    directory.mkdir(parents=True, exist_ok=True)
    worlds = (SOURCE, RECEIVER, DONOR, VISITOR)
    if any((directory / f"{w}.sqlite").exists() for w in worlds):
        raise ValueError("the repair example needs fresh journals for its four vats")
    with Mesh(members(directory, worlds)) as mesh:
        parked = prepare(mesh)
        park_relay(mesh)
    # The owner and donor reopen their journals. They finish without the source.
    with Mesh(members(directory, (RECEIVER, DONOR))) as mesh:
        admission = finish(mesh, parked)
    with Mesh(members(directory, (RECEIVER, VISITOR))) as mesh:
        projection = finish_relay(mesh, admission)
    with Mesh(members(directory, (VISITOR, DONOR))) as mesh:
        union = finish_growth(mesh, projection)
    with Mesh(members(directory, (VISITOR,))) as mesh:
        covered = finish_offline(mesh)
    return {"repair": admission, "relay": projection, "growth": union, "offline": covered}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, help="retain the four vat journals in a fresh directory")
    args = parser.parse_args()
    if args.directory is None:
        with TemporaryDirectory() as tmp:
            result = run(Path(tmp))
    else:
        result = run(args.directory)
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
