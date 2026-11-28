"""World-indexed publication and replacement on a running native dispatch desk.

A yard departure may authorize restoration of a donor at the rail platform.
The station has already reached that platform by its own departure. Only a
reply served after installation advances the station from that public world.
"""
from dataclasses import replace
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples.installed_dispatch import INGRESS, SOCKET, WITNESSED, StationOffice, prepare, settle
from examples.mounted_dispatch import DESKS, DISPATCH, allow
from runtime.interaction_contract import InteractionContract
from runtime.interaction_install import Registry, Target
from runtime.interaction_machine import reply_words
from runtime.interaction_net import InteractionNet
from runtime.vat import Refused


DAY = (70, 1, 2, 501, 1, 500, 0)
NIGHT = (71, 1, 2, 501, 1, 500, 0)
SLEEPER = (81, 0, 1, 502, 1)
SERVICE = InteractionContract((
    ((DAY, (1, 0)),),
    ((SLEEPER, (2,)),),
    ((DAY, (1, 0)), (NIGHT, (1, 0))),
))
ARRIVAL = (3, (*SLEEPER, 502, 1, 2))

# This wire keeps the original menu. A private third state reached after the
# first rail arrival silently sends the next harbor departure to platform 80.
DIVERSION = [
    DISPATCH[0],
    [DISPATCH[1][0], [20, 81, [[502, 2, 2]]]],
    [[10, 70, [[501, 1, 0], [500, 0, 0]]], DISPATCH[0][1]],
]


class InstalledContract(unittest.TestCase):
    def setUp(self):
        self.routing = CheckedRouting()
        self.addCleanup(self.routing.close)
        self.machine = CheckedResidentMachine()
        self.addCleanup(self.machine.close)

    def graph(self, origin, wire=DISPATCH, *, exchange=None):
        net = InteractionNet(allow, origin=origin, admission=self.routing,
                             machine=self.machine.exchange if exchange is None else exchange)
        net.mount("desk", DESKS, wires=[wire])
        net.source(INGRESS, "words", mode="event")
        net.source("button", "words", mode="event")
        net.source("arrival", "words")
        return net

    def publish_desk(self, registry, world=0):
        registry.open(SOCKET, "desk", ingress=INGRESS, signal="arrival", event="button",
                      contract=SERVICE, world=world)
        settle(registry)

    def serve(self, registry, tag, body):
        ticket = registry.net.value(SOCKET)
        source = "arrival" if tag == 502 else "button"
        registry.net.publish(source, reply_words(ticket, tag, body))
        settle(registry)
        return registry.net.value(SOCKET)[0]

    def deliver(self, registry, packet):
        registry.net.publish(INGRESS, packet)
        result, = settle(registry)
        return result

    def test_advanced_donor_installs_at_receiver_world_and_only_new_replies_advance_it(self):
        night, _, _ = prepare(self.routing, self.machine.exchange)
        office = StationOffice(night, WITNESSED)
        station = Registry(self.graph("central"), office)
        self.publish_desk(station)
        self.assertEqual(self.serve(station, 501, [4]), 81)
        target = station.cut(SOCKET)
        self.assertEqual(target.world, 1)
        for wrong_world in (0, None):
            with self.subTest(wrong_world=wrong_world):
                wrong = replace(target, world=wrong_world).address(night)
                self.assertEqual(self.deliver(station, wrong).status, "stale")
                self.assertIsNone(office.last_lease)
                self.assertEqual(station.cut(SOCKET), target)

        packet = station.request(SOCKET, night)
        self.assertEqual(Target.decode(packet)[0], target)
        self.assertEqual(self.deliver(station, packet).status, "installed")
        self.assertEqual(office.last_lease.request.target, target)
        self.assertEqual(station.cut(SOCKET).world, 1)
        active = station.active(SOCKET)
        self.assertEqual(station.net.machine_state(active)["admitted"], (WITNESSED[0][1],))
        self.assertEqual(self.serve(station, 502, [2]), 71)

        # Snapshot before another cut asks for the lazily computed world. The
        # saved checkpoint must skip exactly the archived departure, then fold
        # the arrival the station's installed desk actually served.
        replay = {"desk": WITNESSED, active: (*WITNESSED, ARRIVAL)}
        reopened = Registry.resume(station.snapshot(), allow, office, machine_cut=replay,
                                   admission=self.routing, machine=self.machine.exchange)
        branch = station.fork("branch", allow, office, machine_cut=replay)
        self.assertEqual(station.cut(SOCKET), reopened.cut(SOCKET))
        self.assertNotEqual(station.cut(SOCKET).incarnation, branch.cut(SOCKET).incarnation)
        for registry in (station, reopened, branch):
            with self.subTest(origin=registry.net.origin):
                self.assertEqual(registry.cut(SOCKET).world, 2)
                self.assertEqual(self.serve(registry, 500, []), 70)
                self.assertEqual(registry.cut(SOCKET).world, 0)

    def test_opening_an_already_advanced_desk_checks_its_reached_offer(self):
        net = self.graph("platform")
        registry = Registry(net, lambda request: False)
        net.connect("button", "desk", "event")
        net.publish("button", reply_words(net.value("desk"), 501, [4]))
        settle(registry)
        self.assertEqual(net.machine_state("desk")["pc"], 3)
        with self.assertRaises(Refused):
            self.publish_desk(registry, world=0)
        self.publish_desk(registry, world=1)
        self.assertEqual(registry.cut(SOCKET).world, 1)
        self.assertEqual(self.serve(registry, 502, [2]), 70)
        self.assertEqual(registry.cut(SOCKET).world, 2)

    def test_same_menu_replacement_diverges_only_after_three_replies(self):
        yard = Registry(self.graph("yard", DIVERSION), lambda request: False)
        diversion = yard.capture("desk")
        station = Registry(self.graph("central"), StationOffice(diversion, ()))
        self.assertEqual(station.capture("desk").signature, diversion.signature)
        self.publish_desk(station)
        target = station.cut(SOCKET)
        refused = self.deliver(station, station.request(SOCKET, diversion))
        self.assertEqual(refused.status, "incompatible")
        self.assertIn("after reply tags (501, 502, 501)", refused.detail)
        self.assertEqual(station.cut(SOCKET), target)
        self.assertEqual(station.receipts(SOCKET), ())

        # Run the reported witness at both desks. The first two offers agree.
        yard.open(SOCKET, "desk", ingress=INGRESS, signal="arrival", event="button")
        settle(yard)
        for registry, last in ((station, 81), (yard, 80)):
            with self.subTest(origin=registry.net.origin):
                self.assertEqual(self.serve(registry, 501, [4]), 81)
                self.assertEqual(self.serve(registry, 502, [2]), 70)
                self.assertEqual(self.serve(registry, 501, [4]), last)

    def test_install_retries_same_receipt_when_native_certificate_worker_returns(self):
        available = True

        def exchange(request):
            if request[0] == 7 and not available:
                return []
            return self.machine.exchange(request)

        net = self.graph("station", exchange=exchange)
        package = net.capture_resident("desk")
        station = Registry(net, StationOffice(package, ()))
        self.publish_desk(station)
        target = station.cut(SOCKET)
        packet = station.request(SOCKET, package)
        net.publish(INGRESS, packet)
        available = False
        with self.assertRaisesRegex(RuntimeError, "opcode 7"):
            station.advance()
        self.assertEqual(station.active(SOCKET), "desk")
        self.assertEqual(station.cut(SOCKET), target)
        self.assertEqual(station.receipts(SOCKET), ())

        available = True
        station.advance()
        self.assertEqual([outcome.status for outcome in station.outcomes], ["installed"])
        receipt, = station.receipts(SOCKET)
        self.assertEqual(receipt.value, packet)
        self.assertEqual(station.cut(SOCKET).generation, target.generation + 1)
