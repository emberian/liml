"""Native routing regression cases. Run python3 -m unittest cake.interactionNetChecks."""
import itertools
import unittest
from dataclasses import replace

from cake.interactionNetBackend import CheckedRouting
from runtime.interaction_net import InteractionNet, Route, host_admission


class CheckedRouteTests(unittest.TestCase):
    def setUp(self):
        self.gate = self.enterContext(CheckedRouting())

    def test_host_agrees_with_native_on_every_routing_field(self):
        route = Route("provider", "view", "slot", 5, "fork-a")
        changed_field = [None, route, replace(route, provider="other"),
                         replace(route, sink="other"), replace(route, slot="other"),
                         replace(route, epoch=4), replace(route, origin="fork-b")]
        for bound, permit, last, n, react in itertools.product(
                changed_field, (True, False), (None, 0, 1, 2 ** 100),
                (0, 1, 2, 2 ** 100, 2 ** 100 + 1), (True, False)):
            args = (bound, route, permit, last, n, react)
            self.assertEqual(self.gate(*args), host_admission(*args), args)

    def test_native_turn_produces_only_the_live_view_patch(self):
        net = InteractionNet(lambda _: True, admission=self.gate)
        net.source("first", "text")
        net.source("second", "text")
        net.node("ui", "view")
        old = net.connect("first", "ui")
        net.reply(old, 100, "queued under first provider")
        new = net.connect("second", "ui")
        net.reply(new, 0, "second provider")
        net.reply(new, 0, "replay")
        net.reply(new, 1, "second provider")
        self.assertEqual(net.advance(), [{"view": "ui", "value": "second provider"}])
        self.assertEqual(net.reading("ui"), (1, "second provider"))
        net.reply(new, 2, None)
        net.reply(new, 1, "arrived late")
        self.assertEqual(net.advance(), [{"view": "ui", "value": None}])
        self.assertEqual(net.reading("ui"), (2, None))

    def test_snapshot_rechecks_destination_grant_and_preserves_next_batch(self):
        net = InteractionNet(lambda _: True, admission=self.gate)
        net.source("s", "text")
        net.node("cache", "hold")
        net.node("ui", "view")
        net.connect("s", "cache")
        net.connect("cache", "ui")
        net.publish("s", "saved")
        self.assertEqual(net.advance(), [])
        self.assertEqual(net.pending(), 1)
        image = net.snapshot()
        refused = InteractionNet.resume(image, lambda _: False, admission=self.gate)
        self.assertEqual(refused.advance(), [])
        self.assertIsNone(refused.value("ui"))
        allowed = InteractionNet.resume(image, lambda _: True, admission=self.gate)
        self.assertEqual(allowed.advance(), [{"view": "ui", "value": "saved"}])

    def test_sibling_origins_and_repeated_events(self):
        net = InteractionNet(lambda _: True, admission=self.gate)
        net.source("click", "text", mode="event")
        net.node("counter", "count", kind="text")
        net.connect("click", "counter")
        left = net.fork("left", lambda _: True)
        right = net.fork("right", lambda _: True)
        live = left.connect("click", "counter")
        stale = right.connect("click", "counter")
        self.assertEqual(live.epoch, stale.epoch)
        for r, cursor in ((live, 1), (stale, 100), (live, 2), (live, 2)):
            left.reply(r, cursor, "same click")
        left.advance()
        self.assertEqual(left.value("counter"), 2)
        self.assertEqual(left.cursor("counter"), 2)


if __name__ == "__main__":
    unittest.main()
