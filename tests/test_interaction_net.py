"""Temporal behavior of the typed interaction graph and portable UI."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import reactive_view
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


if __name__ == "__main__":
    unittest.main()
