"""End-to-end tests for registering and rehydrating a live scene projection."""
import unittest
from unittest.mock import patch

from cake.interactionNetBackend import CheckedRouting
from examples.frustum_interest import allow, run, settle, viewer
from runtime.frustum_feed import FrustumFeed
from runtime.frustum_view import NeedBaseline, RejectedInput, SceneAuthority, ScreenFrame, ScreenSplice, mesh
from runtime.interaction_net import InteractionNet


class FrustumInterestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.admission = CheckedRouting()
        cls.addClassCleanup(cls.admission.close)

    def setUp(self):
        self.net = viewer(self.admission)
        self.scene = SceneAuthority(36, [mesh(1)])
        self.feed = FrustumFeed(self.net, "geometry", self.scene)

    def open_camera(self):
        self.net.publish("camera", True)
        settle(self.net, self.feed)
        return self.net.route("lens")

    def test_same_pixels_different_live_continuations_and_fork(self):
        result = run(self.admission)
        self.assertEqual(result["initial"]["rows"], result["reacquired"]["rows"])
        self.assertEqual((result["first_splice"]["offset"], result["second_splice"]["offset"]), (0, 2))
        self.assertEqual((result["asleep_deliveries"], result["stale_replies"]), (0, 0))
        self.assertEqual(result["recovery"], [
            {"stream": 10, "revision": 5}, {"stream": 10, "revision": 5, "rows": (9,)}])
        self.assertEqual((result["screen"], result["parent_screen"]), ((9,), (2, 1, 1)))

    def test_pending_open_is_portable_but_child_only_opens_its_own_address(self):
        self.net.publish("camera", True)
        self.net.advance()
        parent = self.net.route("lens")
        self.net.source("radar", "words", mode="event")
        self.net.demand("scope", "radar", listeners=("enabled",))
        self.net.connect("camera", "scope", "enabled")
        self.net.advance()
        image = self.net.snapshot()
        resumed = InteractionNet.resume(image, allow, admission=self.admission)
        radar = resumed.take_registrations("radar")
        self.assertEqual([n.route for n in radar], [resumed.route("scope")])
        original, = resumed.take_registrations("geometry")
        self.assertEqual((original.action, original.route, original.kind, original.mode),
                         ("open", parent, "words", "event"))
        child = self.net.fork("relay", allow)
        opened, = child.take_registrations("geometry")
        self.assertEqual((opened.action, opened.route.origin), ("open", "relay"))
        self.assertGreater(opened.route.epoch, parent.epoch)
        denied = self.net.fork("blind", lambda r: r.provider != "geometry")
        self.assertEqual(denied.take_registrations("geometry"), ())
        self.assertIsNone(denied.route("lens"))
        self.assertEqual(self.net.route("lens"), parent)
        self.assertEqual(self.net.take_registrations("geometry"), (original,))

    def test_source_restart_keeps_pending_order_and_uses_a_fresh_transport_cursor(self):
        route = self.open_camera()
        self.feed.publish(self.scene.splice(1, 0, [mesh(2)]))
        old_cursor = self.net.pending_readings([route])[route][0]
        resumed = InteractionNet.resume(self.net.snapshot(), allow, admission=self.admission)
        fresh = FrustumFeed(resumed, "geometry", self.scene)
        self.assertEqual(fresh.synchronize(), 1)
        self.assertEqual(resumed.pending_readings([route])[route][0], old_cursor + 1)
        receipts = settle(resumed, fresh)
        self.assertEqual([type(r) for r in receipts], [ScreenSplice, ScreenFrame])
        self.assertEqual(resumed.frustum_state("viewport")["screen"], (2, 3))

    def test_baseline_read_retries_after_source_failure_and_is_shared_between_listeners(self):
        self.net.publish("camera", True)
        self.net.publish("inspector", True)
        self.net.advance()
        actual = self.scene.baseline()
        with patch.object(self.scene, "baseline", side_effect=[OSError("busy"), actual]) as read:
            with self.assertRaises(OSError):
                self.feed.synchronize()
            self.assertEqual(self.feed.synchronize(), 1)
            self.assertEqual(self.feed.synchronize(), 0)
            self.assertEqual(read.call_count, 2)
        self.assertEqual(settle(self.net, self.feed), [ScreenFrame(36, 0, (2,))])

    def test_invalid_occurrence_yields_an_error_and_cannot_stall_the_following_edit(self):
        self.open_camera()
        self.feed.publish((999,))
        self.feed.publish(self.scene.splice(0, 1, [mesh(2)]))
        self.assertEqual(settle(self.net, self.feed), [
            RejectedInput(), ScreenSplice(36, 1, 0, (2,), (3,))])
        self.assertEqual(self.net.frustum_state("viewport")["screen"], (3,))

    def test_retired_request_waits_for_a_new_real_registration(self):
        self.open_camera()
        self.scene.splice(0, 1, [mesh(3)])
        self.feed.publish(self.scene.splice(0, 1, [mesh(4)]))
        self.net.advance()
        self.net.advance()  # the request is now queued at display
        self.net.publish("camera", False)
        with patch.object(self.scene, "baseline", side_effect=AssertionError("asleep")):
            self.assertEqual(settle(self.net, self.feed), [NeedBaseline(36, 2)])
        self.assertIsNone(self.net.route("lens"))
        self.assertTrue(self.net.frustum_state("viewport")["needs_baseline"])
        self.net.publish("camera", True)
        self.assertEqual(settle(self.net, self.feed), [ScreenFrame(36, 2, (5,))])
        self.assertFalse(self.net.frustum_state("viewport")["needs_baseline"])


if __name__ == "__main__":
    unittest.main()
