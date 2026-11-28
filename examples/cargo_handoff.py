"""Carry an operating dock desk to a second custodian with its unpaid cargo fields.

    python3 examples/cargo_handoff.py --dock quarantine
    python3 examples/cargo_handoff.py --capture OUT --dock cold
    python3 examples/cargo_handoff.py --resume OUT/cargo.parcel --receiver IN

The last command needs only the parcel and the receiving installation.
"""
import argparse
from contextlib import closing
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from calculus.check import load
from calculus.reply import archive_parts
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.interaction_machine import ReplayRefused, reply_words
from runtime.interaction_net import InteractionNet
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store

YARD, PILOT, STATION = 1, 2, 3
SOURCE_FIELDS, TARGET_FIELDS, SOURCE_ROOT, TARGET_ROOT = 50, 51, 150, 151
CONTROL, INBOUND = 52, 53
PARCEL = "cargo.parcel"
CUSTODY = 90
OLD_LOT, NEW_LOT, RECEIPT_WITNESS = 401, 402, 780
DOCKS = {"cold": 61, "quarantine": 62}

# Program counters 1 and 2 advertise the two selected depots. They recognize
# both pre-regraft and post-regraft registry roots. The next control will
# accept only that depot's own receipt callback.
DESK = (
    (5, "event", ((61, 0, 1), (62, 0, 2))),
    (10, "event", ((13, 1, 3), (17, 1, 3))),
    (20, "event", ((13, 1, 4), (17, 1, 4))),
    (110, "event", ((10, 1, 5),)),
    (120, "event", ((20, 1, 6),)),
    (210, "event", ()),
    (220, "event", ()),
)
LOT = {"ground": [{"var": "result"}, {"var": "depot"}]}
RECEIPT = {"ground": [{"var": "depot"}, {"lit": CUSTODY}]}
SCHEMA = {"read": {"as": "depot", "type": "Nat", "then": {
    "read": {"as": "lot", "type": LOT, "then": {
        "read": {"as": "receipt", "type": RECEIPT, "then": {
            "return": {"type": RECEIPT, "term": {"var": "receipt"}}}}}}}}}


def flight_facts():
    return load(ROOT / "calculus/examples/grow-request.json")["facts"] + [[2, 13, 202], [3, 13, 203]]


def flight(mesh, serial, clock, offer, answer):
    """Complete a fresh locally held conversion using a remotely published answer."""
    request = load(ROOT / "calculus/examples/grow-request.json")
    request.pop("facts")
    request.update(fresh=[], seams=[], select={"old": 2}, reply=999)
    request["old"][0].update(clock=clock, term={"add": [{"var": 2}, {"lit": 10}]})
    mesh.invoke(PILOT, dict(op="start-conversion", branch=serial, count=1, request=request))
    mesh.invoke(PILOT, dict(op="publish-conversion-replies", root=200 + serial,
                            replies=[{"offer": offer, "reply": answer}]))
    mesh.carry_conversion(PILOT, serial, 100 + serial, YARD, serial,
                          reply_provider={"world": PILOT, "root": 200 + serial})
    return expect(mesh.advance(YARD, serial), "returned", reply=answer)


def dispatched(admission, machine, dock):
    net = InteractionNet(lambda route: True, origin="cargo-yard", admission=admission, machine=machine)
    net.mount("dispatch", DESK)
    net.source("loader", "words", mode="event")
    net.connect("loader", "dispatch", "event")
    ticket = net.value("dispatch")
    net.publish("loader", reply_words(ticket, DOCKS[dock]))
    net.advance()
    package = net.capture_resident("dispatch")
    if len(package.history) != 1:
        raise ValueError("the dock desk did not accept the loader's dispatch")
    return package


def prepare(directory, depot):
    facts = flight_facts()
    with Mesh(members(directory, (YARD, PILOT))) as mesh:
        mesh.invoke(PILOT, dict(op="growth-cut", version=0, facts=facts))
        # This custodian already admits the donor lot. Its outgoing seal can
        # travel with that history; only the receiver controls its live cut.
        mesh.invoke(YARD, dict(op="growth-cut", version=0, facts=[
            *facts, [13, depot, OLD_LOT], [17, depot, OLD_LOT], [17, depot, NEW_LOT],
            [depot, CUSTODY, RECEIPT_WITNESS]]))
        prior = flight(mesh, 21, ["swap"], [13, 0, 1, 3, 100, 101], 203)
        current = flight(mesh, 22, ["swap", "swap"], [13, 0, 0, 7, 100, 100], 202)
        expect(mesh.invoke(YARD, dict(op="start-fields", branch=SOURCE_FIELDS, conversion=21,
                                      schema=SCHEMA)), "awaiting-field", address=["nat"])
        opened = expect(mesh.invoke(YARD, dict(op="supply-field", branch=SOURCE_FIELDS, revision=0,
                                               value=depot)), "awaiting-field",
                        address=["ground", prior["value"], depot])
        moved = expect(mesh.invoke(YARD, dict(op="regraft-fields", branch=TARGET_FIELDS,
                           source={"branch": SOURCE_FIELDS, "revision": 1, "root": SOURCE_ROOT},
                           conversion=22, schema=SCHEMA, program={"field": [0, 0]})), "awaiting-field",
                       address=["ground", current["value"], depot], mapped_fields=[depot], revision=1)
    return {"flight_replies": [prior["reply"], current["reply"]], "source_reply": current["source_reply"],
            "flight_clocks": [prior["clock_code"], current["clock_code"]], "before": opened["address"],
            "after": moved["address"], "received_fields": moved["received_fields"]}


def capture(directory, dock):
    from runtime.field_interaction import FieldInteraction

    directory.mkdir(parents=True, exist_ok=True)
    if any((directory / item).exists() for item in (PARCEL, f"{YARD}.sqlite", f"{PILOT}.sqlite")):
        raise ValueError("capture needs a new cargo yard")
    with CheckedRouting() as admission, CheckedResidentMachine() as machine:
        resident = dispatched(admission, machine.exchange, dock)
        # The live program published the Nat that we now feed to the field
        # worker. The author's dock command is a different word altogether.
        depot = resident.offer[0]
        transfer = prepare(directory, depot)
        with closing(Store(directory / f"{YARD}.sqlite", YARD, NativeKernel())) as store:
            bridge = FieldInteraction(store, admission=admission, machine=machine.exchange, permit=lambda route: True)
            parcel = bridge.capture(TARGET_FIELDS, TARGET_ROOT, resident)
        (directory / PARCEL).write_bytes(parcel)
    return {"dock": dock, "depot": depot, "desk_pc": resident.pc, "loader_message": resident.history[0],
            "parcel_bytes": len(parcel), **transfer}


def authorizes_cargo(image, resident):
    """Receiving source policy ties one field pin and paid depot to this dock program."""
    return ((image["world"], image["root"], image["branch"]) == (YARD, TARGET_ROOT, TARGET_FIELDS)
            and image["revision"] == 1 and image["schema"] == SCHEMA
            and resident.resident == DESK and resident.entry == 0 and resident.wires == ()
            and len(resident.history) == 1 and archive_parts(image["archive"])[0] == [resident.offer[0]])


def receiving_rows():
    """Independent local admission table covering licensed desk events at each issuing PC."""
    departure = (5, 1, 2, 61, 0, 62, 0)
    rows = [(0, (*departure, tag, 0)) for tag in DOCKS.values()]
    for pc, depot in ((1, 10), (2, 20)):
        offer = (depot, 1, 2, 13, 1, 17, 1)
        rows.extend((pc, (*offer, 17, 1, lot)) for lot in (OLD_LOT, NEW_LOT))
    rows.extend([(3, (110, 1, 1, 10, 1, 10, 1, RECEIPT_WITNESS)),
                 (4, (120, 1, 1, 20, 1, 20, 1, RECEIPT_WITNESS))])
    return rows


def answer(pair, branch, ticket, value, rows, *, tag=None):
    # The address quoted to op32 contains both indices, the issued flight,
    # and the entire paid prefix. The root names this desk's native callback.
    return pair.submit(branch, field_ticket=ticket["field_ticket"], resident_ticket=ticket["resident_ticket"],
                       tag=ticket["address"][1] if tag is None else tag, value=value, allowed=rows)


def change(store, *, add=(), remove=()):
    cut = store.turn({"op": "growth-cut"})
    return store.turn({"op": "growth-cut", "version": cut["version"],
                       "facts": [row for row in cut["facts"] if row not in remove] + list(add)})


def resume(parcel_path, directory):
    from runtime.field_interaction import FieldInteraction

    data = parcel_path.read_bytes()
    directory.mkdir(parents=True, exist_ok=True)
    db = directory / f"{STATION}.sqlite"
    if db.exists():
        raise ValueError("use a fresh receiving journal for this two-branch demonstration")
    rows = receiving_rows()
    with closing(Store(db, STATION, NativeKernel())) as store, CheckedRouting() as admission, \
            CheckedResidentMachine() as machine:
        # This station admits a licensed lot and its receipt witness at each
        # destination. The donor's extra lot is deliberately absent.
        change(store, add=flight_facts() + [[17, d, OLD_LOT] for d in (10, 20)]
               + [[d, CUSTODY, RECEIPT_WITNESS] for d in (10, 20)])
        pair = FieldInteraction(store, admission=admission, machine=machine.exchange, permit=lambda route: True)
        try:
            pair.install(INBOUND, data, authorize=authorizes_cargo, allowed=[])
        except ReplayRefused as refusal:
            unlicensed = {"offset": refusal.offset, "pc": refusal.pc, "reason": refusal.reason}
        else:
            raise ValueError("install accepted a loader command without a receiver replay grant")

        for branch in (INBOUND, CONTROL):
            expect(pair.install(branch, data, authorize=authorizes_cargo, allowed=rows), "installed")
        waiting = expect(pair.poll(INBOUND, allowed=rows), "awaiting-field", revision=1)
        _, registry, depot = waiting["address"]
        control = pair.poll(CONTROL, allowed=rows)
        old = expect(answer(pair, CONTROL, control, OLD_LOT, rows), "awaiting-field",
                     received_fields=[depot, OLD_LOT])

        donor = [registry, depot, NEW_LOT]
        blocked = expect(answer(pair, INBOUND, waiting, NEW_LOT, rows), "missing-facts",
                         missing_facts=[donor], revision=1, pc=waiting["pc"])
        historical = store.one("SELECT image FROM field_imports WHERE world=? AND root=?",
                               str(YARD), str(TARGET_ROOT))
        if donor not in historical["last_cut"]["facts"]:
            raise ValueError("the pinned donor did not supply this lot")
        change(store, add=[donor])
        funded = pair.poll(INBOUND, allowed=rows)
        same_offer = (waiting["field_ticket"], waiting["resident_ticket"]) == (
            funded["field_ticket"], funded["resident_ticket"])
        if not same_offer:
            raise ValueError("funding an unpaid witness changed its issuing ticket")

        # The very same input bytes now pass both workers. Revoking the
        # earlier lot blocks even the later receipt until its premise returns.
        next_field = expect(answer(pair, INBOUND, waiting, NEW_LOT, rows), "awaiting-field",
                            received_fields=[depot, NEW_LOT], address=["ground", depot, CUSTODY], revision=2)
        change(store, remove=[donor])
        revoked = expect(pair.poll(INBOUND, allowed=rows), "missing-facts", missing_facts=[donor], revision=2)
        change(store, add=[donor])
        wrong = expect(answer(pair, INBOUND, next_field, RECEIPT_WITNESS, rows, tag=registry),
                       "resident-refused", pc=next_field["pc"], revision=2)
        done = expect(answer(pair, INBOUND, next_field, RECEIPT_WITNESS, rows), "returned", value=RECEIPT_WITNESS,
                      received_fields=[depot, NEW_LOT, RECEIPT_WITNESS], address=["ground", depot, CUSTODY])
        repeated = expect(answer(pair, INBOUND, next_field, RECEIPT_WITNESS, rows), "returned", duplicate=True)
        journal = store.turn({"op": "inspect", "branch": INBOUND})["events"]
        settled = sum(e["op"] == "fields-return" for e in journal)
        paired = sum(e["op"] == "field-resident-step" for e in journal)
        if (settled, paired) != (1, 2):
            raise ValueError("the receiving vat did not record exactly two accepted fields and one return")
        return {"world": STATION, "depot": depot, "open_address": waiting["address"],
                "unlicensed_history": unlicensed, "other_branch_fields": old["received_fields"],
                "unfunded_lot": blocked["missing_facts"], "same_offer_after_donation": same_offer,
                "donor_native_reply": blocked["field_answer"], "revoked_prefix": revoked["missing_facts"],
                "callback_address": next_field["address"], "wrong_callback": wrong["status"],
                "callback_tag": next_field["address"][1], "accepted_fields": done["received_fields"],
                "receipt_witness": done["value"], "native_callback_reply": done["resident_answer"], "terminal_label": done["resident_ticket"][0],
                "committed_field_events": paired, "settlements": settled, "duplicate": repeated["duplicate"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, metavar="DIRECTORY", help="seal the live dock and regrafted field")
    mode.add_argument("--resume", type=Path, metavar="PARCEL", help="open cargo bytes with the sender offline")
    parser.add_argument("--receiver", type=Path, metavar="DIRECTORY", help="keep a fresh receiving journal")
    parser.add_argument("--dock", choices=DOCKS, default="cold", help="dispatch command at the originating yard")
    args = parser.parse_args()
    if args.capture and args.receiver:
        parser.error("use --receiver with --resume or the full journey")
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        if args.capture:
            result = capture(args.capture, args.dock)
        elif args.resume:
            result = resume(args.resume, args.receiver or scratch)
        else:
            yard = scratch / "yard"
            result = {"departure": capture(yard, args.dock),
                      "arrival": resume(yard / PARCEL, args.receiver or scratch / "station")}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
