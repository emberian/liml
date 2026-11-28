"""Install and fork a live desk whose private wrapper was attached mid-run."""
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples.installed_dispatch import settle
from examples.mounted_dispatch import allow
from runtime.interaction_install import Lease, Registry, Target
from runtime.interaction_machine import Mounted, ReplayRefused, reply_words
from runtime.interaction_net import InteractionNet
from runtime.interaction_package import EnvelopedPackage, ReplayStages, ResidentPackage


SOURCE = [[10, "event", [[5, 1, 1]]], [11, "event", [[6, 1, 0]]]]
INNER = [[[10, 20, [[7, 5, 1 - pc]]], [11, 21, [[8, 6, 1 - pc]]]] for pc in range(2)]
OUTER = [[[20, 30 + 2 * pc, [[17, 7, 1 - pc]]],
          [21, 31 + 2 * pc, [[18, 8, 1 - pc]]]] for pc in range(2)]
# The receiving office witnessed these messages in two different control spaces.
OLD_GRANT = ((0, (20, 1, 1, 7, 1, 7, 1, 42)),)
NEW_GRANT = ((6, (31, 1, 1, 18, 1, 18, 1, 73)),)


def rails(exchange):
    options = {"entry": 0, "resident": SOURCE, "wires": [INNER]}
    live = Mounted.install("yard", options, exchange)
    ticket = live.ticket("yard")
    if not live.consume(reply_words(ticket, 7, [42]), ticket, "event"):
        raise AssertionError("yard counter refused its departure")
    day = ResidentPackage.capture(live, options)
    archive, night = day.envelop("night", exchange, [OUTER], allowed=OLD_GRANT)
    ticket = night.ticket("yard")
    if not night.consume(reply_words(ticket, 18, [73]), ticket, "event"):
        raise AssertionError("night counter refused its arrival")
    return archive.capture(night), ReplayStages(OLD_GRANT, NEW_GRANT)


class InstalledEnvelope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.routing = CheckedRouting()
        cls.addClassCleanup(cls.routing.close)
        cls.worker = CheckedResidentMachine()
        cls.addClassCleanup(cls.worker.close)
        cls.package, cls.grants = rails(cls.worker.exchange)

    def station(self):
        self.receiving = self.grants
        self.authority = lambda request: Lease.issue(request, self.receiving)
        net = InteractionNet(allow, origin="central", admission=self.routing, machine=self.worker.exchange)
        net.mount("day", SOURCE, wires=[INNER, OUTER])
        net.source("install", "words", mode="event")
        net.source("passenger", "words", mode="event")
        station = Registry(net, self.authority)
        station.open("desk", "day", ingress="install", event="passenger")
        settle(station)
        return station

    def deliver(self, station, packet):
        station.net.publish("install", packet)
        outcome, = settle(station)
        return outcome

    def test_addressed_install_needs_both_independent_receiving_grants(self):
        station = self.station()
        target = station.cut("desk")
        packet = station.request("desk", self.package)
        self.assertEqual(Target.decode(packet), (target, self.package))
        for revoked in (ReplayStages((), NEW_GRANT), ReplayStages(OLD_GRANT, ())):
            self.receiving = revoked
            with self.subTest(revoked=revoked):
                self.assertEqual(self.deliver(station, packet).status, "replay-refused")
                self.assertEqual(station.cut("desk"), target)
                self.assertEqual(station.receipts("desk"), ())
        self.receiving = self.grants
        self.assertEqual(self.deliver(station, packet).status, "installed")
        self.assertEqual(station.capture(station.active("desk")), self.package)
        self.assertEqual(station.net.value("desk")[0], 32)
        self.assertEqual(self.deliver(station, packet).status, "stale")

    def test_reopening_audits_the_boundary_and_accumulates_only_live_outer_replies(self):
        station = self.station()
        packet = station.request("desk", self.package)
        self.assertEqual(self.deliver(station, packet).status, "installed")
        active = station.active("desk")
        image = station.snapshot()
        for grants, pc in ((ReplayStages((), NEW_GRANT), 0), (ReplayStages(OLD_GRANT, ()), 6)):
            with self.subTest(grants=grants), self.assertRaises(ReplayRefused) as failure:
                station.fork("branch", allow, self.authority, machine_cut={active: grants})
            self.assertEqual((failure.exception.pc, failure.exception.reason), (pc, 2))

        cut = {active: self.grants}
        same = Registry.resume(image, allow, self.authority, machine_cut=cut,
                               admission=self.routing, machine=self.worker.exchange)
        fork = station.fork("branch", allow, self.authority, machine_cut=cut)
        self.assertEqual(same.cut("desk"), station.cut("desk"))
        self.assertNotEqual(fork.cut("desk").incarnation, station.cut("desk").incarnation)
        for registry, payload in ((same, 19), (fork, 97)):
            with self.subTest(origin=registry.net.origin):
                self.assertEqual(registry.capture(active), self.package)
                ticket = registry.net.value("desk")
                registry.net.publish("passenger", reply_words(ticket, 17, [payload]))
                settle(registry)
                captured = registry.capture(active)
                self.assertIsInstance(captured, EnvelopedPackage)
                self.assertEqual(captured.inner, self.package.inner)
                msg = (32, 1, 1, 17, 1, 17, 1, payload)
                self.assertEqual(captured.outer.history, (*self.package.outer.history, msg))
                self.assertEqual((captured.coordinates(captured.outer.pc), registry.net.value("desk")[0]),
                                 ((1, (1, 0)), 31))
        self.assertEqual(station.capture(active), self.package)
