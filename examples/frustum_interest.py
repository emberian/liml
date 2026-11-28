"""Open, withdraw and fork a shared scene subscription through checked routing."""
from dataclasses import asdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.interactionNetBackend import CheckedRouting
from runtime import json_words
from runtime.frustum_feed import FrustumFeed
from runtime.frustum_view import NeedBaseline, SceneAuthority, decode_patch, mesh, outside
from runtime.interaction_net import InteractionNet


def allow(route):
    return True


def viewer(admission):
    graph = InteractionNet(allow, origin="bridge", admission=admission)
    graph.source("geometry", "words", mode="event")
    graph.demand("lens", "geometry", listeners=("camera", "inspector"))
    graph.node("viewport", "frustum")
    graph.node("display", "hold", kind="words", mode="event")
    graph.connect("lens", "viewport")
    graph.connect("viewport", "display")
    for name in ("camera", "inspector"):
        graph.source(name, "bool")
        graph.connect(name, "lens", name)
    return graph


def settle(graph, feed):
    receipts = []
    while True:
        started = feed.synchronize()
        if not started and not graph.pending():
            return receipts
        accepted = []
        graph.advance(delivered=accepted)
        for delivery in accepted:
            if delivery.route.sink == "display":
                receipt = decode_patch(delivery.value)
                receipts.append(receipt)
                if isinstance(receipt, NeedBaseline) and receipt.stream == feed.scene.stream:
                    route = graph.recheck_interest("lens")
                    if route is not None:
                        # A request may have reached the display after the last
                        # listener left. A new registration gets a fresh frame.
                        feed.repair(route)


def run(admission):
    graph = viewer(admission)
    scene = SceneAuthority(10, [outside(99), mesh(0, 0)])
    feed = FrustumFeed(graph, "geometry", scene)
    graph.publish("camera", True)
    initial, = settle(graph, feed)
    graph.publish("inspector", True)
    graph.publish("camera", False)
    settle(graph, feed)
    first = graph.route("lens")
    feed.publish(scene.splice(1, 0, [mesh(1)]))
    inserted, = settle(graph, feed)
    graph.publish("inspector", False)
    settle(graph, feed)
    before = graph.frustum_state("viewport")
    hidden = scene.splice(0, 3, [mesh(0, 0), outside(88)])
    hidden_deliveries = feed.publish(hidden)
    parked = graph.snapshot()

    child = InteractionNet.resume(parked, allow, origin="relay", admission=admission)
    receiving = FrustumFeed(child, "geometry", scene)
    child.publish("camera", True)
    renewed, = settle(child, receiving)
    child.reply(first, 1000, hidden)
    stale = settle(child, receiving)
    receiving.publish(scene.splice(1, 0, [mesh(1)]))
    moved, = settle(child, receiving)

    # One edit gets lost between the authority and the receiver. The later
    # edit cannot be installed without the missing anchor rank. Ask for a
    # current frame from the registered source and install its complete display.
    scene.splice(0, 1, [outside(4)])
    receiving.publish(scene.splice(1, 1, [mesh(8)]))
    recovered = settle(child, receiving)
    return dict(initial=asdict(initial), first_splice=asdict(inserted),
                parked_at=before["revision"], asleep_deliveries=hidden_deliveries,
                reacquired=asdict(renewed), second_splice=asdict(moved),
                stale_replies=len(stale), recovery=[asdict(r) for r in recovered],
                screen=child.frustum_state("viewport")["screen"],
                parent_screen=graph.frustum_state("viewport")["screen"])


if __name__ == "__main__":
    with CheckedRouting() as admission:
        print(json_words.dumps(run(admission), indent=2))
