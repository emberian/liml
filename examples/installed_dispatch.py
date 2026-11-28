"""Deliver a running night-service desk to a station and try it from two clients.

Run with python3 examples/installed_dispatch.py. Both route admission and
resident compilation, replay and execution use the native CakeML workers.
"""
from contextlib import ExitStack
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.mounted_dispatch import DESKS, DISPATCH, allow
from runtime import json_words
from runtime.interaction_install import Lease, Registry
from runtime.interaction_machine import reply_words
from runtime.interaction_net import InteractionNet


# Only the successor of the 502 arrival in wire state 1 changes. The old
# desk returns to state 0; night service keeps the night harbor sign lit.
NIGHT_SERVICE = [DISPATCH[0], [DISPATCH[1][0], [20, 81, [[502, 2, 1]]]]]
# The station witnessed departure 501 with payload 4 at its entry desk.
# This receiving record is independent of the history in the delivered package.
DEPARTURE = (70, 1, 2, 501, 1, 500, 0, 501, 1, 4)
WITNESSED = ((0, DEPARTURE),)
MISMATCHED = ((0, (*DEPARTURE[:-1], 5)),)
SOCKET = "passenger-desk"
INGRESS = "upgrades"


class StationOffice:
    def __init__(self, package, rows):
        self.approved = package.words()
        self.rows = rows
        self.last_lease = None
        self.foreign_lease = None

    def __call__(self, request):
        if request.package.words() != self.approved:
            return False
        if self.foreign_lease is not None:
            return self.foreign_lease
        if self.rows is None:
            return None
        self.last_lease = Lease.issue(request, self.rows)
        return self.last_lease


def prepare(admission, machine):
    yard = InteractionNet(allow, origin="yard", admission=admission, machine=machine)
    yard.mount("night", DESKS, wires=[NIGHT_SERVICE])
    yard.source("yard-button", "words", mode="event")
    yard.connect("yard-button", "night", "event")
    initial = yard.machine_state("night")
    yard.publish("yard-button", reply_words(yard.value("night"), 501, [4]))
    yard.advance()
    after = yard.machine_state("night")
    yard_registry = Registry(yard, lambda request: False)
    package = yard_registry.capture("night")
    # This desk initially offers the ordinary ferry, but also describes an
    # uncontracted platform 82 elsewhere in its compiled menu.
    wrong_menu = [[DISPATCH[0][0], [20, 82, [[502, 2, 0]]]], DISPATCH[1]]
    yard.mount("diversion", DESKS, wires=[wrong_menu])
    return package, yard_registry.capture("diversion"), {
        "entry": initial["pc"], "saved": after["pc"], "offer": after["offer"][0],
        "departures": len(after["admitted"])}


def station(admission, machine, office):
    net = InteractionNet(allow, origin="central", admission=admission, machine=machine)
    net.mount("day", DESKS, wires=[DISPATCH])
    net.source(INGRESS, "words", mode="event")
    net.source("button", "words", mode="event")
    net.source("arrival", "words")
    registry = Registry(net, office)
    registry.open(SOCKET, "day", ingress=INGRESS, event="button", signal="arrival")
    net.node("label", "word", index=0)
    net.node("bulletin", "lookup", kind="nat", result_kind="text", rows=[
        [70, "Day ferry boarding"], [71, "Night ferry boarding"],
        [80, "Local train arriving"], [81, "Sleeper arriving"],
    ])
    net.node("station-board", "view")
    net.connect(SOCKET, "label")
    net.connect("label", "bulletin")
    net.connect("bulletin", "station-board")
    settle(registry)
    return registry


def settle(registry):
    outcomes = []
    while registry.net.pending():
        registry.advance()
        outcomes.extend(registry.outcomes)
    return outcomes


def deliver(registry, packet):
    registry.net.publish(INGRESS, packet)
    result, = settle(registry)
    return result.status


def passenger(registry, source, ticket, tag, body):
    registry.net.publish(source, reply_words(ticket, tag, body))
    settle(registry)
    return registry.net.value("station-board")


def admitted(registry):
    return registry.net.machine_state(registry.active(SOCKET))["admitted"]


def refuses_arrival(registry, retired):
    net = registry.net
    desk = registry.active(SOCKET)
    cursor = net.cursor(desk, "signal")
    previous, ticket = admitted(registry), net.value(SOCKET)
    reply = reply_words(retired, 502, [9])
    net.publish("arrival", reply)
    settle(registry)
    next_cursor, received = net.reading(desk, "signal")
    return (next_cursor != cursor and received == reply
            and admitted(registry) == previous and net.value(SOCKET) == ticket)


def run(admission, machine):
    package, diversion, yard = prepare(admission, machine)
    office = StationOffice(diversion, ())
    central = station(admission, machine, office)
    old = central.active(SOCKET)
    incompatible = deliver(central, central.request(SOCKET, diversion))
    office.approved, office.rows = package.words(), MISMATCHED
    failed = deliver(central, central.request(SOCKET, package))
    after_failure = passenger(central, "button", central.net.value(SOCKET), 501, [4])

    office.rows = None
    deferred = deliver(central, central.request(SOCKET, package))
    day_rail = central.net.value(SOCKET)
    after_defer = passenger(central, "arrival", day_rail, 502, [2])
    office.rows = WITNESSED
    retry, = central.retry(SOCKET)
    day = {"wrong_menu": incompatible, "failure": failed, "after_failure": after_failure,
           "deferral": deferred, "retry_after_trip": retry.status,
           "after_deferral": after_defer, "still_active": central.active(SOCKET) == old,
           "passenger_replies": len(admitted(central))}

    # Fork before delivery. At this cut the old desks and the intended
    # replacement agree, but each station needs its own addressed grant.
    central_packet = central.request(SOCKET, package)
    branch_office = StationOffice(package, WITNESSED)
    # The receiving fork also reaudits the two trips its day desk served.
    day_trips = {"day": [*WITNESSED, (3, (81, 0, 1, 502, 1, 502, 1, 2))]}
    branch = central.fork("branch", allow, branch_office, machine_cut=day_trips)
    accepted = deliver(central, central_packet)
    old_branch = branch.active(SOCKET)
    foreign_packet = deliver(branch, central_packet)
    branch_office.foreign_lease = office.last_lease
    foreign_lease = deliver(branch, branch.request(SOCKET, package))
    branch_unchanged = branch.active(SOCKET) == old_branch
    branch_office.foreign_lease = None
    branch_accepted = deliver(branch, branch.request(SOCKET, package))

    central_rail = central.net.value(SOCKET)
    branch_rail = branch.net.value(SOCKET)
    # All three tickets have the rail label and the same 502 signature.
    # Their issuers distinguish the retired desk and the two new desks.
    before = admitted(central)
    old_reply_refused = refuses_arrival(central, day_rail)
    foreign_reply_refused = refuses_arrival(branch, central_rail)
    central.net.node("night-shift-board", "view")
    central.net.connect("bulletin", "night-shift-board")
    settle(central)
    late_reading = central.net.value("night-shift-board")
    after_upgrade = passenger(central, "arrival", central_rail, 502, [2])
    after_branch_upgrade = passenger(branch, "arrival", branch_rail, 502, [2])
    return {"yard": yard, "day": day, "installed": accepted,
            "replayed_history": before == (DEPARTURE,),
            "same_rail_descriptor": day_rail[:5] == central_rail[:5] == branch_rail[:5],
            "distinct_rail_tickets": len({day_rail, central_rail, branch_rail}) == 3,
            "retired_reply_refused": old_reply_refused, "board": after_upgrade,
            "late_board": [late_reading, central.net.value("night-shift-board")],
            "fork": {"old_packet": foreign_packet, "old_lease": foreign_lease,
                     "kept_day_desk": branch_unchanged, "installed": branch_accepted,
                     "foreign_reply_refused": foreign_reply_refused, "board": after_branch_upgrade}}


if __name__ == "__main__":
    from cake.interactionNetBackend import CheckedRouting
    from cake.interactionResidentBackend import CheckedResidentMachine

    with ExitStack() as workers:
        routing = workers.enter_context(CheckedRouting())
        resident = workers.enter_context(CheckedResidentMachine())
        print(json_words.dumps(run(routing, resident.exchange), indent=2))
