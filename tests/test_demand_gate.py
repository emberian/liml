"""A live subscription stops at a real routing boundary when its final lens sleeps."""
import unittest

from runtime import json_words
from runtime.interaction_net import InteractionNet
from runtime.vat import Refused


def allow(route):
    return True


def drain(net):
    result = []
    while net.pending():
        result.extend(net.advance())
    return result


def panel(kind, mode, permit=allow):
    net = InteractionNet(permit)
    net.source("archive", kind, mode=mode)
    net.demand("query", "archive", listeners=("camera", "inspector"))
    for lens in ("camera", "inspector"):
        net.source(lens, "bool")
        net.connect(lens, "query", lens)
    return net


class DemandTests(unittest.TestCase):
    def test_canonical_key_order_and_older_screenshot_reopen_nested_gates(self):
        net = InteractionNet(allow)
        net.source("z", "text")
        net.demand("b", "z", listeners=("here",))
        net.demand("a", "b", listeners=("here",))
        net.source("eye", "bool")
        for gate in ("a", "b"):
            net.connect("eye", gate, "here")
        net.publish("eye", True)
        net.publish("z", "current")
        drain(net)
        data = json_words.loads(net.snapshot())
        data["version"] = 3
        del data["registrations"], data["frusta"]
        reopened = InteractionNet.resume(json_words.dumps(data, sort_keys=True), allow)
        self.assertEqual(reopened.value("a"), "current")
        self.assertEqual(reopened.active_registrations("z"), (net.route("b"),))

    def test_two_lenses_share_one_input_and_coalesce_a_sleeping_signal(self):
        net = panel("text", "signal")
        net.node("label", "render", template="Active {}")
        net.node("display", "view")
        net.connect("query", "label")
        net.connect("label", "display")
        net.publish("archive", "first")
        self.assertEqual(net.pending(), 0)
        net.publish("camera", True)
        self.assertEqual(drain(net), [{"view": "display", "value": "Active first"}])
        one = net.route("query")
        net.publish("inspector", True)
        net.publish("camera", False)
        self.assertEqual(drain(net), [])
        self.assertEqual(net.route("query"), one)
        net.publish("inspector", False)
        self.assertEqual(drain(net), [{"view": "display", "value": None}])
        for value in ("hidden A", "hidden B", "latest"):
            net.publish("archive", value)
        self.assertEqual(net.pending(), 0)
        self.assertIsNone(net.value("label"))
        image = net.snapshot()
        branch = InteractionNet.resume(image, allow, origin="third")
        branch.publish("inspector", True)
        self.assertEqual(drain(branch), [{"view": "display", "value": "Active latest"}])
        self.assertNotEqual(branch.route("query"), one)
        self.assertIsNone(net.route("query"))

    def test_lapsed_event_stream_runs_no_missed_effects_on_resume(self):
        net = panel("port", "event")
        net.node("picks", "count", kind="port")
        net.connect("query", "picks")
        net.publish("camera", True)
        drain(net)
        net.publish("archive", "ship")
        drain(net)
        old = net.route("query")
        net.publish("camera", False)
        net.publish("archive", "ship")  # queued after withdrawal in this batch
        drain(net)
        net.publish("archive", "ship")
        self.assertEqual(net.pending(), 0)
        self.assertEqual(net.value("picks"), 1)
        offered = net.fork("lens-b", allow)
        offered.publish("camera", True)
        drain(offered)
        self.assertEqual(offered.value("picks"), 1)
        offered.reply(old, 150, "ship")
        offered.publish("archive", "ship")
        offered.publish("archive", "ship")
        drain(offered)
        self.assertEqual(offered.value("picks"), 3)

    def test_restore_rechecks_interest_and_data_separately(self):
        net = panel("text", "signal")
        net.publish("camera", True)
        net.publish("archive", "old")
        drain(net)
        net.publish("archive", "sensitive")
        image = net.snapshot()
        for blocked in ("camera", "archive"):
            blocked_now = {blocked}
            policy = lambda r: r.provider not in blocked_now
            child = InteractionNet.resume(image, policy, origin=blocked)
            self.assertIsNone(child.route("query"))
            self.assertIsNone(child.value("query"))
            drain(child)
            self.assertIsNone(child.value("query"))
            blocked_now.clear()
            renewed = child.recheck_interest("query")
            self.assertEqual(renewed.origin, blocked)
            drain(child)
            self.assertEqual(child.value("query"), "sensitive")

    def test_revocation_before_accepted_delivery_closes_gate(self):
        blocked = set()
        net = panel("words", "event", lambda r: r.provider not in blocked)
        net.publish("camera", True)
        drain(net)
        net.publish("archive", [1])
        blocked.add("camera")
        drain(net)
        self.assertIsNone(net.value("query"))
        self.assertIsNone(net.route("query"))

    def test_gate_controls_its_own_binding(self):
        net = panel("words", "event")
        original = net.snapshot()
        with self.assertRaises(Refused):
            net.connect("archive", "query")
        with self.assertRaises(Refused):
            net.disconnect("query")
        with self.assertRaises(Refused):
            net.node("lie", "demand", provider="archive", listeners=["x"], kind="text", mode="signal")
        self.assertEqual(original, net.snapshot())


if __name__ == "__main__":
    unittest.main()
