"""A receiver changes its local frame and cut while the observer keeps its PC/registers."""
import os
from pathlib import Path
import unittest

from runtime.interaction_net import InteractionNet
from runtime.language import NativeKernel
from runtime.observer_port import ObserverPort
from runtime.vat import Refused


# Literal version-one image and archived inputs to rew_capture_left / rew_move_refused.
START = [1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 1, 3, 5, 0, 0, 99, 2, 4, 2, 0, 1, 0]
LEFT = [200, 1, 4, 4, 11, 0, 0, 3, 0, 1, 0, 2, 2, 7, 0, 0, 9, 1, 0, 2, 0, 0, 0, 1, 2, 7, 2, 1, 6, 2, 1,
        6, 1, 7, 13, 13, 0, 0, 4, 100, 100, 1, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 100, 0, 1, 13, 1, 13, 6]
RIGHT = [200, 2, 8, 7, 4, 11, 0, 0, 3, 0, 1, 0, 2, 2, 7, 0, 0, 9, 1, 0, 2, 0, 0, 0, 1, 2, 7, 2, 1, 6, 2, 1,
         6, 1, 7, 13, 13, 0, 0, 8, 100, 100, 1, 0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 100, 0, 1, 13, 1, 13, 6]
BASE = [(0, 13, 100), (2, 13, 200)]


class ObserverDelivery(unittest.TestCase):
    def test_delivery_requires_a_granted_route(self):
        net = InteractionNet(lambda route: False)
        receiver = ObserverPort("listen")
        receiver.install(net)
        net.source("issued", "words")
        net.connect("issued", "listen")
        net.publish("issued", START)
        net.advance()
        with self.assertRaises(Refused):
            receiver.pulse(net, self.fail, fuel=1, frame=RIGHT)

    @unittest.skipUnless(os.environ.get("OBSERVER_WORKER"), "set OBSERVER_WORKER to the checked observer executable")
    def test_native_relocation_across_image(self):
        run = NativeKernel(Path(os.environ["OBSERVER_WORKER"])).packet
        net = InteractionNet(lambda route: True)
        left, right = ObserverPort("left"), ObserverPort("right")
        left.install(net)
        right.install(net)
        net.source("initial", "words")
        net.node("consumer", "hold", kind="words")
        net.connect("initial", "left")
        net.connect("left.capture", "right")
        net.connect("right.result", "consumer")
        net.publish("initial", START)
        net.advance()
        left.pulse(net, run, fuel=2, frame=LEFT, facts=BASE)
        self.assertIsNone(net.value("right"))
        net = InteractionNet.resume(net.snapshot(), lambda route: True)
        net.advance()
        self.assertEqual(net.value("right")[:6], (1, 2, 4, 4, 11, 0))
        missing = right.pulse(net, run, fuel=1, frame=RIGHT)
        self.assertEqual(missing, (0, 7, 2, 0, 13, 100, 2, 13, 200))
        self.assertEqual(net.value("right.capture"), net.value("right"))
        refused = right.pulse(net, run, fuel=1, frame=RIGHT, facts=BASE)
        self.assertEqual(refused[6:10], (4, 8, 15, 11))
        self.assertEqual(net.value("right.capture"), net.value("right"))
        right.pulse(net, run, fuel=1, frame=RIGHT, facts=[(8, 15, 11), *BASE])
        self.assertIsNone(net.value("consumer"))
        net.advance()
        self.assertEqual(net.value("consumer"), (8, 15, 11))
