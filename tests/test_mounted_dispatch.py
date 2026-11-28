"""Compiled resident control selects a real source and survives a receiving graph image."""
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples import mounted_dispatch as demo
from examples.reactive_view import settle
from runtime import json_words
from runtime.interaction_machine import ReplayRefused, reply_words
from runtime.interaction_net import InteractionNet
from runtime.vat import Refused


class MountedDispatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.routing = CheckedRouting()
        cls.addClassCleanup(cls.routing.close)
        cls.worker = CheckedResidentMachine()
        cls.addClassCleanup(cls.worker.close)

    def test_depot_handoff_rechecks_grant_offer_and_binding(self):
        result = demo.run(self.routing, self.worker.exchange)
        headline = lambda value: {"view": "headline", "value": value}
        self.assertEqual(result["first"], [headline("Ferry Juniper boarding")])
        self.assertEqual(result["offer_labels"], [70, 81, 70])
        self.assertEqual(result["moved"], [headline(None), headline("Sleeper on Platform 2")])
        self.assertEqual(result["returned"], [headline(None), headline("Ferry Juniper boarding")])
        self.assertEqual(result["current"], "Sleeper on Platform 2")
        for item in ("closed", "old_offer", "retired_binding"):
            self.assertEqual(result[item], [])

    def test_signal_event_arity_and_unreachable_archive(self):
        net = demo.desk(self.routing, self.worker.exchange)
        settle(net)
        harbor = net.value("desk")
        net.publish("arrival", reply_words(harbor, 501, [4]))
        net.publish("button", reply_words(harbor, 501, []))
        settle(net)
        self.assertEqual(net.value("desk"), harbor)
        self.assertEqual(net.cursor("desk", "event"), 1)
        net.publish("button", reply_words(harbor, 501, [4]))
        settle(net)
        data = json_words.loads(net.snapshot())
        self.assertEqual(len(data["machines"]["desk"]["history"]), 1)
        self.assertEqual(data["machines"]["desk"]["history"][0][-2:], [1, 4])
        data["machines"]["desk"]["history"][0][0] = 999
        with self.assertRaises(Refused):
            InteractionNet.resume(json_words.dumps(data), demo.allow, admission=self.routing,
                                  machine=self.worker.exchange)

    def test_destination_reaudits_prior_message_including_payload(self):
        net = demo.desk(self.routing, self.worker.exchange)
        settle(net)
        prior = net.machine_state("desk")["pc"]
        net.publish("button", reply_words(net.value("desk"), 501, [4]))
        settle(net)
        archive = net.snapshot()
        msg, = net.machine_state("desk")["admitted"]
        allowed = {"desk": [(prior, msg)]}
        opts = dict(machine=self.worker.exchange, admission=self.routing)
        restored = InteractionNet.resume(archive, demo.allow, machine_cut=allowed, **opts)
        self.assertEqual(restored.machine_state("desk"), net.machine_state("desk"))
        changed = {"desk": [(prior, (*msg[:-1], 5))]}
        with self.assertRaises(ReplayRefused) as denied:
            InteractionNet.resume(archive, demo.allow, machine_cut=changed, **opts)
        self.assertEqual((denied.exception.offset, denied.exception.pc, denied.exception.reason),
                         (0, prior, 2))

    def test_bad_private_wire_is_refused_before_a_port_is_installed(self):
        net = InteractionNet(demo.allow, admission=self.routing, machine=self.worker.exchange)
        before = net.snapshot()
        missing_second_offer = [[demo.DISPATCH[0][0]]]
        with self.assertRaises(Refused):
            net.mount("desk", demo.DESKS, wires=[missing_second_offer])
        self.assertEqual(net.snapshot(), before)

    def test_failed_machine_call_leaves_the_pending_envelope_retryable(self):
        fail_once = True
        def backend(request):
            nonlocal fail_once
            if request[0] == 3 and fail_once:
                fail_once = False
                raise OSError("transport unavailable")
            return self.worker.exchange(request)

        net = demo.desk(self.routing, backend)
        settle(net)
        net.publish("button", reply_words(net.value("desk"), 501, [4]))
        with self.assertRaises(OSError):
            net.advance()
        self.assertIsNone(net.cursor("desk", "event"))
        self.assertEqual(net.machine_state("desk")["admitted"], ())
        settle(net)
        self.assertEqual(net.value("headline"), "Sleeper on Platform 2")
        self.assertEqual(len(net.machine_state("desk")["admitted"]), 1)

    def test_second_wire_and_nonzero_entry(self):
        # This additional UI wire renames every published label and preserves the
        # complete signature, including the different event/signal arities.
        outer = [[[70, 700, [[1, 501, 0], [0, 500, 0]]],
                  [71, 701, [[1, 501, 0], [0, 500, 0]]],
                  [80, 800, [[2, 502, 0]]], [81, 801, [[2, 502, 0]]]]]
        net = InteractionNet(demo.allow, admission=self.routing, machine=self.worker.exchange)
        net.mount("nested", demo.DESKS, wires=[demo.DISPATCH, outer], entry=1)
        rail = net.value("nested")
        self.assertEqual(rail[:5], (800, 0, 1, 2, 1))
        net.source("arrival", "words")
        net.connect("arrival", "nested", "signal")
        net.publish("arrival", reply_words(rail, 2, [7]))
        net.advance()
        self.assertEqual(net.value("nested")[0], 700)

    def test_divergent_forks_cannot_spend_each_others_new_offer(self):
        net = demo.desk(self.routing, self.worker.exchange)
        settle(net)
        first = net.value("desk")
        net.publish("button", reply_words(first, 501, [8]))
        left, right = net.fork("left", demo.allow), net.fork("right", demo.allow)
        settle(left)
        settle(right)
        l, r = left.value("desk"), right.value("desk")
        self.assertEqual(l[:5], r[:5])
        self.assertNotEqual(l, r)
        right.publish("arrival", reply_words(l, 502, [2]))
        settle(right)
        self.assertEqual(right.value("desk"), r)


if __name__ == "__main__":
    unittest.main()
