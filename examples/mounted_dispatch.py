"""A guarded dispatch desk compiled into a reactive view.

The harbor button expects an event. The rail desk expects a signal. A private
wire rewrites offer labels and reply tags and switches desks after departure.
"""
import argparse
from contextlib import ExitStack
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.interactionNetBackend import CheckedRouting
from examples.reactive_view import settle
from runtime import json_words
from runtime.interaction_machine import ReplayRefused, reply_words
from runtime.interaction_net import InteractionNet, host_admission


DESKS = [[10, "event", [[1, 1, 1], [0, 0, 0]]], [20, "signal", [[2, 1, 0]]]]
DISPATCH = [
    [[10, 70, [[501, 1, 1], [500, 0, 0]]], [20, 80, [[502, 2, 0]]]],
    [[10, 71, [[501, 1, 1], [500, 0, 0]]], [20, 81, [[502, 2, 0]]]],
]


def allow(route):
    return True


def desk(admission, machine):
    net = InteractionNet(allow, origin="depot", admission=admission, machine=machine)
    net.mount("desk", DESKS, wires=[DISPATCH])
    net.source("button", "words", mode="event")
    net.source("relief", "words", mode="event")
    net.source("arrival", "words")
    net.source("harbor", "text")
    net.source("rail", "text")
    net.node("offer-label", "word", index=0)
    net.node("feed", "lookup", kind="nat", result_kind="port",
             rows=[[70, "harbor"], [71, "harbor"], [80, "rail"], [81, "rail"]])
    net.node("feed-value", "switch", kind="text")
    net.node("headline", "view")
    net.connect("button", "desk", "event")
    net.connect("arrival", "desk", "signal")
    net.connect("desk", "offer-label")
    net.connect("offer-label", "feed")
    net.connect("feed", "feed-value", "select")
    net.connect("feed-value", "headline")
    net.publish("harbor", "Ferry Juniper boarding")
    net.publish("rail", "Sleeper on Platform 2")
    return net


def run(admission, machine):
    net = desk(admission, machine)
    first = settle(net)
    harbor_ticket = net.value("desk")
    old = net.route("desk", "event")
    net.reply(old, 1, reply_words(harbor_ticket, 501, [4]))
    image = net.snapshot()
    net = InteractionNet.resume(image, allow, admission=admission, machine=machine)
    restricted = InteractionNet.resume(image, lambda r: r.sink != "desk",
                                      origin="closed", admission=admission, machine=machine)
    moved = settle(net)
    denied = settle(restricted)
    state = net.machine_state("desk")
    accepted, = state["admitted"]
    rail_image = net.snapshot()
    params = dict(admission=admission, machine=machine)
    matched = InteractionNet.resume(rail_image, allow, machine_cut={"desk": [(state["entry"], accepted)]},
                                    **params)
    try:
        InteractionNet.resume(rail_image, allow, machine_cut={"desk": []}, **params)
    except ReplayRefused as stop:
        first_refusal = {"offset": stop.offset, "pc": stop.pc, "reason": stop.reason}
    else:
        raise AssertionError("unfunded archived reply was accepted")
    rail_ticket = net.value("desk")
    net.publish("arrival", reply_words(rail_ticket, 502, [2]))
    returned = settle(net)
    second_ticket = net.value("desk")
    # Same public label, distinct outstanding request. The earlier event cannot spend it.
    net.reply(old, 2, reply_words(harbor_ticket, 501, [5]))
    stale_offer = settle(net)
    net.reply(old, 3, reply_words(second_ticket, 501, [6]))
    relief = net.connect("relief", "desk", "event")
    stale_route = settle(net)
    net.reply(relief, 0, reply_words(second_ticket, 501, [7]))
    rerouted = settle(net)
    return {"audited_pc": matched.machine_state("desk")["pc"], "unfunded": first_refusal,
            "first": first, "moved": moved, "closed": denied, "returned": returned,
            "offer_labels": [harbor_ticket[0], rail_ticket[0], second_ticket[0]],
            "old_offer": stale_offer, "retired_binding": stale_route,
            "relief": rerouted, "current": net.value("headline")}


def interact(admission, machine):
    net = desk(admission, machine)
    saved = None
    print("Dispatch desk. Commands: depart, arrive, save, restore, quit")
    while True:
        for patch in settle(net):
            print(f"{patch['view']}: {patch['value'] or '[empty]'}")
        try:
            key = input("> ").strip()
        except EOFError:
            return
        ticket = net.value("desk")
        if key == "depart":
            net.publish("button", reply_words(ticket, 501, [4]))
        elif key == "arrive":
            net.publish("arrival", reply_words(ticket, 502, [2]))
        elif key == "save":
            saved = net.snapshot()
            print("Dispatch screen saved.")
        elif key == "restore" and saved is not None:
            net = InteractionNet.resume(saved, allow, admission=admission, machine=machine)
            print(f"headline: {net.value('headline') or '[empty]'}")
        elif key == "quit":
            return
        else:
            print("Use depart at the harbor, arrive at the rail desk, save, restore, or quit.")


def session(*, interactive=False, host_routing=False):
    from cake.interactionResidentBackend import CheckedResidentMachine

    with ExitStack() as workers:
        admission = host_admission if host_routing else workers.enter_context(CheckedRouting())
        machine = workers.enter_context(CheckedResidentMachine()).exchange
        if interactive:
            interact(admission, machine)
        else:
            print(json_words.dumps(run(admission, machine), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interactive", action="store_true")
    parser.add_argument("--host-routing", action="store_true",
                        help="use Python for route admission and native resident execution")
    args = parser.parse_args()
    session(interactive=args.interactive, host_routing=args.host_routing)
