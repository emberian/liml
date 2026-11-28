"""Temporal behavior of the typed interaction graph and portable UI."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import reactive_view
from runtime import json_words
from runtime.interaction_net import InteractionNet
from runtime.vat import Refused


def allow(route):
    return True


class InteractionTests(unittest.TestCase):
    def test_control_value_rebinds_widget_and_old_message_cannot_reanimate_it(self):
        trace = reactive_view.run()
        patches = lambda *values: [{"view": "headline", "value": v} for v in values]
        self.assertEqual(trace["initial"], patches("Dispatch · Ferry Juniper at Pier 4"))
        self.assertEqual(trace["reconnected"], patches(None, "Dispatch · Westbound sleeper at Platform 2"))
        self.assertEqual(trace["restricted_fork"], patches(None))
        self.assertEqual(trace["filtered"], patches(None))
        self.assertEqual(trace["fresh_match"], patches("Dispatch · Juniper shuttle at Platform 5"))

    def test_route_payload_captured_in_flight_and_destination_grant(self):
        net = InteractionNet(allow)
        net.source("archive", "words")
        net.node("tail", "word", index=1)
        net.source("offer", "route")
        net.node("parked", "hold", kind="route")
        net.connect("offer", "parked")
        old = net.connect("archive", "tail")
        net.publish("offer", old)
        original = [5, 18]
        net.reply(old, 7, original)
        original[1] = 100
        im = net.snapshot()
        clone = InteractionNet.resume(im, lambda r: r.provider != "archive")
        net.advance()
        clone.advance()
        self.assertEqual(net.value("parked"), clone.value("parked"))
        self.assertEqual(net.value("tail"), 18)
        self.assertIsNone(clone.value("tail"))
        self.assertIsNone(clone.cursor("tail"))
        self.assertEqual(net.reading("tail"), (7, (5, 18)))
        net.reply(net.value("parked"), 8, None)
        net.advance()
        self.assertIsNone(net.value("tail"))
        self.assertEqual(net.reading("tail"), (8, None))

    def test_feedback_takes_one_hop_per_turn_and_can_be_cut(self):
        net = InteractionNet(allow)
        net.node("flip", "not")
        feedback = net.connect("flip", "flip")
        net.reply(feedback, 0, False)
        for expected in (True, False, True, False):
            net.advance()
            self.assertIs(net.value("flip"), expected)
            self.assertEqual(net.pending(), 1)
        im = net.snapshot()
        clone = InteractionNet.resume(im, allow)
        self.assertEqual(im, clone.snapshot())
        net.disconnect("flip")
        net.advance()
        self.assertEqual(net.pending(), 0)
        self.assertIsNone(net.value("flip"))
        clone.advance()
        self.assertIs(clone.value("flip"), True)

    def test_same_provider_aba_stale_cursors_and_divergent_fork_handles(self):
        net = InteractionNet(allow)
        net.source("a", "text")
        net.node("ui", "view")
        old = net.connect("a", "ui")
        fork = net.fork("branch-2", allow)
        net.disconnect("ui")
        fork.disconnect("ui")
        new = net.connect("a", "ui")
        other = fork.connect("a", "ui")
        self.assertEqual(new.epoch, other.epoch)
        self.assertNotEqual(new, other)
        for ticket, cursor, value in ((new, 3, "current"), (old, 101, "old"),
                                      (other, 80, "other branch"), (new, 2, "out of order"),
                                      (new, 3, "same cursor"), (new, 4, "current")):
            net.reply(ticket, cursor, value)
        self.assertEqual(net.advance(), [{"view": "ui", "value": "current"}])
        self.assertEqual(net.reading("ui"), (4, "current"))

    def test_invalid_routes_and_payloads_leave_graph_intact(self):
        net = InteractionNet(allow)
        net.source("a", "words")
        net.node("ui", "view")
        net.node("hold", "hold", kind="words")
        route = net.connect("a", "hold")
        before = net.snapshot()
        with self.assertRaises(Refused):
            net.connect("a", "ui")
        with self.assertRaises(Refused):
            net.reply(route, 1, [True])
        self.assertEqual(before, net.snapshot())

    def test_delivery_checks_revocation_and_unrelated_observer_stays_quiet(self):
        blocked = set()
        net = InteractionNet(lambda route: route.sink not in blocked)
        net.source("a", "text")
        for name in ("left", "right"):
            net.node(name, "view")
            net.connect("a", name)
        net.publish("a", "a")
        blocked.add("left")
        self.assertEqual(net.advance(), [{"view": "right", "value": "a"}])
        blocked.clear()
        net.reply(net.route("left"), 1, "a")
        self.assertEqual(net.advance(), [{"view": "left", "value": "a"}])
        net.publish("a", "a")
        self.assertEqual(net.pending(), 0)
        self.assertEqual(net.advance(), [])

    def test_two_identical_clicks_are_distinct_and_one_duplicate_ticket_is_ignored(self):
        net = reactive_view.board(allow, clicks=True)
        reactive_view.settle(net)
        before = net.route("selected").epoch
        net.publish("channel", "rail")
        net.publish("channel", "rail")
        # The second ticket can be redelivered at the first hop after a retry.
        net.reply(net.route("pick"), 2, "rail")
        net.advance()
        image = net.snapshot()
        restored = InteractionNet.resume(image, allow)
        denied = net.fork("locked", lambda route: route.sink != "click-count")
        patches = reactive_view.settle(restored)
        reactive_view.settle(denied)
        self.assertEqual([p["value"] for p in patches if p["view"] == "counter"],
                         ["Channel clicks: 1", "Channel clicks: 2"])
        self.assertEqual(restored.route("selected").epoch, before + 2)
        self.assertEqual(restored.value("last-picked"), "rail")
        self.assertEqual(restored.value("click-count"), 2)
        self.assertEqual(denied.value("click-count"), 0)
        restored.node("count-from-now", "count", kind="port")
        restored.connect("pick", "count-from-now")
        reactive_view.settle(restored)
        self.assertEqual(restored.value("count-from-now"), 0)  # no historical clicks on bind

    def test_event_mode_checked_at_endpoint_and_capture_restoration(self):
        net = InteractionNet(allow)
        net.source("ticks", "nat", mode="event")
        net.node("v", "hold", kind="nat")
        net.node("pulse", "react", kind="nat")
        before = net.snapshot()
        with self.assertRaises(Refused):
            net.connect("ticks", "v")
        with self.assertRaises(Refused):
            net.publish("ticks", True)
        with self.assertRaises(Refused):
            net.publish("ticks", None)
        self.assertEqual(before, net.snapshot())
        ticket = net.connect("ticks", "pulse")
        with self.assertRaises(Refused):
            net.reply(ticket, 0, False)
        image = json_words.loads(net.snapshot())
        image["ports"]["pulse"]["slots"]["value"]["mode"] = "signal"
        with self.assertRaises(Refused):
            InteractionNet.resume(json_words.dumps(image), allow)

    def test_an_image_of_another_version_is_refused(self):
        net = InteractionNet(allow)
        net.source("line", "text")
        data = json_words.loads(net.snapshot())
        data["version"] = 5
        with self.assertRaises(Refused):
            InteractionNet.resume(json_words.dumps(data), allow)

    def test_a_revocation_is_part_of_the_image(self):
        net = InteractionNet(allow)
        net.source("line", "text")
        net.node("v", "view")
        net.connect("line", "v")
        net.revoke("line")
        net.publish("line", "incoming")
        resumed = InteractionNet.resume(net.snapshot(), allow)
        fork = net.fork("elsewhere", allow)
        self.assertEqual((resumed.advance(), fork.advance()), ([], []))
        resumed.grant("line")
        resumed.publish("line", "again")
        self.assertEqual(resumed.advance(), [{"view": "v", "value": "again"}])

    def test_pending_readings_and_a_retired_route_in_a_fork(self):
        net = InteractionNet(allow)
        net.source("a", "text")
        net.node("v", "view")
        a = net.connect("a", "v")
        net.reply(a, 2, "first")
        net.reply(a, 1, "older")
        net.reply(a, 2, "duplicate")
        self.assertEqual(net.pending_readings([a]), {a: (2, "first")})
        net.advance()
        old = a
        a = net.connect("a", "v")
        net.reply(old, 50, "retired")
        self.assertEqual(net.pending_readings([old, a]), {})
        fork = net.fork("next", allow)
        self.assertEqual(fork.pending(), 1)
        # The patch that cleared the view at the reconnection travels in the image.
        self.assertEqual(fork.advance(), [{"view": "v", "value": None}])
        self.assertEqual((fork.route("v"), fork.reading("v")), (a, (None, None)))

    def test_port_valued_fold_variants_rewire_without_touching_unrelated_ports(self):
        net = InteractionNet(allow)
        net.source("button", "text", mode="event")
        for k in ("harbor", "rail"):
            net.source(k, "text")
            net.publish(k, k.upper())
        rows = [["harbor", "next", "rail"], ["rail", "next", "harbor"]]
        net.node("selection", "fold", kind="text", state_kind="port", initial="harbor", rows=rows)
        rows.clear()
        net.node("selected", "switch", kind="text")
        net.connect("button", "selection")
        net.connect("selection", "selected", "select")
        reactive_view.settle(net)
        self.assertEqual(net.value("selected"), "HARBOR")
        net.publish("button", "next")
        net.advance()
        self.assertEqual(net.value("selection"), "rail")
        restore = InteractionNet.resume(net.snapshot(), allow)
        reactive_view.settle(restore)
        self.assertEqual(restore.value("selected"), "RAIL")
        restore.publish("button", "next")
        reactive_view.settle(restore)
        self.assertEqual(restore.value("selected"), "HARBOR")
        with self.assertRaises(Refused):
            net.node("bad", "fold", kind="nat", state_kind="text", initial="A",
                     rows=[["A", True, "B"]])
        with self.assertRaises(Refused):
            net.node("bad", "fold", kind="text", state_kind="text", initial="A",
                     rows=[["A", "x", "B"], ["A", "x", "C"]])


if __name__ == "__main__":
    unittest.main()
