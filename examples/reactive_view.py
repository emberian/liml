"""Incremental dispatch-board widget. Run directly or use --interactive."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from runtime import json_words
from runtime.interaction_net import InteractionNet


def board(permit, *, clicks=False):
    net = InteractionNet(permit, origin="dispatch")
    for source in ("harbor", "rail", "query"):
        net.source(source, "text")
    mode = "event" if clicks else "signal"
    net.source("channel", "port", mode=mode)
    net.node("selected", "switch", kind="text", select_mode=mode)
    net.node("filtered", "match")
    net.node("caption", "render", kind="text", template="Dispatch · {}")
    net.node("headline", "view")
    if clicks:
        net.node("pick", "react", kind="port")
        net.node("last-picked", "hold", kind="port", mode="event")
        net.node("click-count", "count", kind="port")
        net.node("click-label", "render", kind="nat", template="Channel clicks: {}")
        net.node("counter", "view")
        net.connect("channel", "pick")
        for name in ("last-picked", "click-count"):
            net.connect("pick", name)
        net.connect("pick", "selected", "select")
        net.connect("click-count", "click-label")
        net.connect("click-label", "counter")
    else:
        net.connect("channel", "selected", "select")
    net.connect("query", "filtered", "query")
    net.connect("selected", "filtered", "text")
    net.connect("filtered", "caption")
    net.connect("caption", "headline")
    net.publish("harbor", "Ferry Juniper at Pier 4")
    net.publish("rail", "Westbound sleeper at Platform 2")
    net.publish("query", "")
    if clicks:
        net.connect("harbor", "selected")
    else:
        net.publish("channel", "harbor")
    return net


def settle(net):
    patches = net.advance()
    # This widget's dataflow becomes quiet after its longest feed-forward path.
    # Feedback nets use advance() explicitly.
    while net.pending():
        patches.extend(net.advance())
    return patches


def run():
    allow = lambda route: True
    net = board(allow)
    initial = settle(net)
    old = net.route("selected")
    net.publish("channel", "rail")
    net.advance()  # rebind now; the latest rail reading is en route
    net.reply(old, 99, "Late harbor bulletin")
    image = net.snapshot()
    resumed = InteractionNet.resume(image, allow)
    # The fork's own worker withdraws the rail grant. Its host permit is unchanged.
    branch = net.fork("inland", allow)
    branch.revoke("rail")
    arrival = settle(resumed)
    denied = settle(branch)
    resumed.publish("query", "Juniper")
    search = settle(resumed)
    resumed.publish("rail", "Juniper shuttle at Platform 5")
    found = settle(resumed)
    # A revocation made before a snapshot is part of the image: the fork is never told about it.
    sealed = board(allow)
    settle(sealed)
    sealed.revoke("rail")
    sealed.publish("channel", "rail")
    heir = sealed.fork("coast", allow)
    inherited = settle(heir)
    widget = board(allow, clicks=True)
    settle(widget)
    widget.publish("channel", "rail")
    widget.publish("channel", "rail")
    widget.advance()  # both button presses are now queued on the pick port
    restored = InteractionNet.resume(widget.snapshot(), allow)
    click_patches = settle(restored)
    return dict(initial=initial, reconnected=arrival, restricted_fork=denied, inherited_revocation=inherited,
                clicks=click_patches, last_clicked=restored.value("last-picked"),
                filtered=search, fresh_match=found)


def interact():
    net = board(lambda route: True, clicks=True)
    print("Dispatch board. Commands: click harbor|rail, search TEXT, harbor TEXT, rail TEXT, quit")
    while True:
        for patch in settle(net):
            print(f"{patch['view']}: {patch['value'] or '[empty]'}")
        try:
            command, _, value = input("> ").partition(" ")
        except EOFError:
            return
        if command == "quit":
            return
        if command in ("click", "use") and value in ("rail", "harbor"):
            net.publish("channel", value)
        elif command == "search":
            net.publish("query", value)
        elif command in ("harbor", "rail"):
            net.publish(command, value)
        else:
            print("Use a channel, change a bulletin, search, or quit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interactive", action="store_true")
    parser.add_argument("--mounted", action="store_true",
                        help="run the dispatch desk with compiled resident and wire source")
    args = parser.parse_args()
    if args.mounted:
        from examples.mounted_dispatch import session
        session(interactive=args.interactive)
    elif args.interactive:
        interact()
    else:
        print(json_words.dumps(run(), indent=2))
