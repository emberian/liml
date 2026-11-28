"""Choose a shuttle gate through a freshly declared operation at an interchange.

Run with python3 examples/scoped_operation.py. Each booking policy makes the
same bulletin call. A generic passenger client uses the resulting gate to ask
the actual departure board for its next departure.
"""
import argparse
from dataclasses import asdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.interactionNetBackend import CheckedRouting
from cake.replay import native_worker
from runtime import json_words
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram, decode_value
from runtime.scoped_operations import OperationFabric

NAT = "Nat"
PAIR = ("Pair", NAT, NAT)
GROUP_GATE, TRANSFER_GATE, WALKUP_GATE = 31, 42, 58
PARTY = (4, 9)  # four passengers arriving on the line 9 shuttle
CHARTER, BOOKING, INTERCHANGE, PASSENGER = 10, 20, 30, 40


def var(name):
    return {"param": name}


def call(operation, argument, binding, continuation):
    return {"perform": {"op": operation, "arg": argument, "bind": binding, "then": continuation}}


def trip_source():
    """A booking client knows how to ask for a gate and read its departure."""
    return call("choose", var("party"), "gate",
                call("departures", var("gate"), "minutes",
                     {"return": {"pair": [var("gate"), var("minutes")]}}))


def bulletin_source():
    """The interchange publishes the eligible group and connecting gates."""
    group = {"if": [{"eq": [{"fst": var("party")}, var("block_size")]}, var("group_gate"), 0]}
    connection = {"if": [{"eq": [{"snd": var("party")}, var("line")]}, var("transfer_gate"), 0]}
    return {"return": {"pair": [group, connection]}}


def preferred_gate(first, second):
    # The bulletin marks an unavailable option with gate 0.
    ranked = {"if": [{"eq": [first, 0]}, {"if": [{"eq": [second, 0]}, var("walkup"), second]}, first]}
    # The passenger's original walk-up board reading is row 0. Trust a boarding
    # recommendation when it comes from the same interchange as the board.
    same_station = {"eq": [{"evidence": [0, "world"]}, {"receipt": ["gates", "return", "world"]}]}
    return {"if": [same_station, ranked, var("walkup")]}


def group_booking_source():
    group, connection = {"fst": var("gates")}, {"snd": var("gates")}
    return call("bulletin", var("party"), "gates", {"return": preferred_gate(group, connection)})


def transfer_booking_source():
    group, connection = {"fst": var("gates")}, {"snd": var("gates")}
    return call("bulletin", var("party"), "gates", {"return": preferred_gate(connection, group)})


def departures_source():
    return {"return": {"if": [{"eq": [var("gate"), var("group_gate")]}, var("group_minutes"),
                              {"if": [{"eq": [var("gate"), var("transfer_gate")]},
                                      var("transfer_minutes"), var("walkup_minutes")]}]}}


def declaration(argument, reply):
    return {"declare": {"argument": argument, "reply": reply, "bind": "service", "then": {"export": "service"}}}


def booking_charter_source():
    waiting = OperationProgram.compile(
        {"gate": NAT}, {"board": (NAT, NAT)}, "Bool",
        call("board", var("gate"), "minutes", {"return": {"if": [{"eq": [var("minutes"), 0]}, False, True]}}))
    return {"run": {"program": waiting.source(), "inputs": {"gate": "walkup"}, "operations": {"board": "schedule"},
                    "bind": "waiting", "then": {"if": {"test": "waiting", "then": declaration(PAIR, NAT),
                                                       "else": {"return": "waiting"}}}}}


def install(vat, operation, argument, program, *, values, services=None):
    return vat.evaluate({"install": {"op": "service", "handler": program.source(), "argument": argument,
                                     "as": "handler", "then": {"export": "handler"}}},
                        operations={"service": operation, **(services or {})}, values=values)


def station_policy(action, sender, receiver, operation, binding):
    return operation.issuer.vat == CHARTER


def run(kernel, admission, *, bulletin_world=INTERCHANGE, party=PARTY, walkup_minutes=20):
    trip = OperationProgram.compile({"party": PAIR}, {"choose": (PAIR, NAT), "departures": (NAT, NAT)},
                                    PAIR, trip_source())
    fabric = OperationFabric(kernel, authorize=station_policy, admission=admission)
    charter = fabric.vat(CHARTER, 1)
    booking = fabric.vat(BOOKING, 2)
    bulletin_office = fabric.vat(bulletin_world, 3)
    departures = fabric.vat(INTERCHANGE, 4)
    passenger = fabric.vat(PASSENGER, 5)

    bulletin = charter.evaluate(declaration(PAIR, PAIR))
    board = charter.evaluate(declaration(NAT, NAT))
    bulletin_at_office = fabric.transfer(charter, bulletin_office, bulletin)
    board_at_interchange = fabric.transfer(charter, departures, board)

    bulletin_program = OperationProgram.compile(
        {"party": PAIR, "block_size": NAT, "line": NAT, "group_gate": NAT, "transfer_gate": NAT},
        {}, PAIR, bulletin_source())
    published_gates = install(bulletin_office, bulletin_at_office, "party", bulletin_program,
                              values={"block_size": 4, "line": 9,
                                      "group_gate": GROUP_GATE, "transfer_gate": TRANSFER_GATE})
    bulletin_at_booking = fabric.transfer(bulletin_office, booking, published_gates)

    board_program = OperationProgram.compile(
        {"gate": NAT, "group_gate": NAT, "transfer_gate": NAT, "group_minutes": NAT,
         "transfer_minutes": NAT, "walkup_minutes": NAT}, {}, NAT, departures_source())
    published_board = install(departures, board_at_interchange, "gate", board_program,
                              values={"group_gate": GROUP_GATE, "transfer_gate": TRANSFER_GATE,
                                      "group_minutes": 14, "transfer_minutes": 7, "walkup_minutes": walkup_minutes})
    board_at_passenger = fabric.transfer(departures, passenger, published_board)

    board_at_charter = fabric.transfer(departures, charter, published_board)
    choose = charter.evaluate(booking_charter_source(), operations={"schedule": board_at_charter},
                              values={"walkup": WALKUP_GATE})
    walkup = charter.evaluations[-1]
    prior = fabric.transfer_evidence(charter, passenger, walkup.rows)
    results = {"walkup": walkup}
    if choose is False:
        return results
    choose_at_booking = fabric.transfer(charter, booking, choose)
    for name, policy in (("group", group_booking_source()), ("transfer", transfer_booking_source())):
        program = OperationProgram.compile({"party": PAIR, "walkup": NAT}, {"bulletin": (PAIR, PAIR)}, NAT, policy)
        handler = install(booking, choose_at_booking, "party", program,
                          values={"walkup": WALKUP_GATE}, services={"bulletin": bulletin_at_booking})
        chosen_policy = fabric.transfer(booking, passenger, handler)
        results[name] = passenger.execute(trip, values={"party": party}, evidence=prior,
                                          operations={"choose": chosen_policy, "departures": board_at_passenger})
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipts", action="store_true", help="show every addressed request and return")
    parser.add_argument("--boarding-now", action="store_true", help="run with the walk-up shuttle already boarding")
    args = parser.parse_args()
    with CheckedRouting() as routing:
        journeys = run(NativeKernel(native_worker()), routing, walkup_minutes=0 if args.boarding_now else 20)
    if args.receipts:
        print(json_words.dumps({name: asdict(journey) for name, journey in journeys.items()}, indent=2))
    else:
        wait = journeys["walkup"].calls[0].row[-1]
        if wait == 0:
            print(f"The walk-up shuttle is boarding at gate {WALKUP_GATE}.")
        else:
            print(f"The walk-up board shows gate {WALKUP_GATE} in {wait} minutes.")
            booking_call, _ = journeys["group"].calls
            bulletin, = booking_call.children
            size, line = decode_value(PAIR, bulletin.question[-1])
            group, connection = decode_value(PAIR, bulletin.row[-1])
            print(f"For {size} passengers from line {line}, the interchange offers group gate {group} "
                  f"and connecting gate {connection}.")
        for name, journey in journeys.items():
            if name == "walkup":
                continue
            gate, minutes = journey.value
            print(f"{name.capitalize()} booking sends the party to gate {gate}. Its board shows {minutes} minutes.")
