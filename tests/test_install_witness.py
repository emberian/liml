"""Carry, repair, and replay a finite contract proof on native dispatch desks."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from tests import test_install_contract as dispatch
from examples.installed_dispatch import NIGHT_SERVICE, SOCKET, WITNESSED
from examples.mounted_dispatch import DISPATCH, allow
from runtime import json_words
from runtime.interaction_contract import InteractionContract
from runtime.interaction_install import Lease, Registry, Target


class CarriedInstallWitness(unittest.TestCase):
    def setUp(self):
        self.desk = dispatch.InstalledContract()
        self.addCleanup(self.desk.doCleanups)
        self.desk.setUp()

    def test_repair_carried_successor_and_fork_at_next_public_world(self):
        donor = Registry(self.desk.graph("night-yard", NIGHT_SERVICE), lambda _: False)
        self.desk.publish_desk(donor)
        self.assertEqual(self.desk.serve(donor, 501, [4]), 81)
        package = donor.capture("desk")
        donated = donor.certificate(SOCKET)
        self.assertEqual(donated.root, (3, 1))

        # This day desk has an additional private wire state. Its sleeper
        # lives at control 4, even though passengers see the same platform.
        old_wire = [*DISPATCH, DISPATCH[0]]
        extra = ()
        requests = []
        arrivals = (*WITNESSED, dispatch.ARRIVAL)

        def authority(request):
            requests.append(request)
            return Lease.issue(request, arrivals, extra_pairs=extra)

        station = Registry(self.desk.graph("central", old_wire), authority)
        self.desk.publish_desk(station)
        self.assertEqual(self.desk.serve(station, 501, [4]), 81)
        wrong_source = station.certificate(SOCKET)
        self.assertEqual(wrong_source.root, (4, 1))
        target = station.cut(SOCKET)

        with patch.object(InteractionContract, "refinement",
                          side_effect=AssertionError("searched for a carried refinement")):
            invalid = self.desk.deliver(station, station.request(SOCKET, package, witness=wrong_source))
            self.assertEqual((invalid.status, invalid.missing, invalid.conflicts),
                             ("invalid-witness", ((3, 1),), ((4, 1),)))
            self.assertEqual(station.pending(SOCKET), ())
            self.assertEqual(station.receipts(SOCKET), ())
            self.assertEqual(station.active(SOCKET), "desk")
            self.assertEqual(station.cut(SOCKET), target)

            # (1, 2) is the night platform's direct successor after arrival.
            # (0, 2) is a valid extra pair outside this desk's reachable graph.
            gap = (1, 2)
            self.assertIn(gap, donated.relation)
            self.assertNotIn((0, 2), donated.relation)
            carried = tuple(pair for pair in donated.relation if pair != gap) + ((0, 2),)
            partial = replace(donated, relation=carried)
            proposal = station.request(SOCKET, package, witness=partial)
            packet = tuple(json_words.loads(json_words.dumps(proposal).encode()))
            address, received, relation = Target.unpack(packet)
            self.assertEqual((address, received.words(), relation), (target, package.words(), carried))

            debt = self.desk.deliver(station, packet)
            self.assertEqual((debt.status, debt.missing, debt.conflicts), ("needs-evidence", (gap,), ()))
            self.assertEqual(station.pending(SOCKET), (debt.delivery,))
            self.assertEqual(station.receipts(SOCKET), ())
            self.assertEqual(station.cut(SOCKET), target)
            self.assertEqual(station.active(SOCKET), "desk")

            extra = debt.missing
            repaired, = station.retry(SOCKET)
            self.assertEqual((repaired.status, repaired.delivery), ("installed", debt.delivery))
            self.assertEqual(requests[-2], requests[-1])
            self.assertEqual(requests[-1].relation, carried)
            self.assertEqual(station.pending(SOCKET), ())
            self.assertEqual(station.receipts(SOCKET), (debt.delivery,))
            self.assertEqual(station.cut(SOCKET).generation, target.generation + 1)
            installed = station.certificate(SOCKET)
            self.assertEqual(installed.root, donated.root)
            self.assertCountEqual(installed.relation, (*carried, gap))

            extra = ()
            self.assertEqual(self.desk.deliver(station, packet).status, "stale")
            self.assertEqual(station.receipts(SOCKET), (debt.delivery,))
            self.assertEqual(self.desk.serve(station, 502, [2]), 71)
            reached = station.certificate(SOCKET)
            self.assertEqual((reached.root, reached.relation), (gap, installed.relation))

            active = station.active(SOCKET)
            branch = station.fork("branch", allow, authority, machine_cut={"desk": WITNESSED, active: arrivals})
            self.assertEqual(branch.certificate(SOCKET), reached)
            advanced = station.capture(active)
            foreign = station.request(SOCKET, advanced, witness=reached)
            count = len(requests)
            self.assertEqual(self.desk.deliver(branch, foreign).status, "stale")
            self.assertEqual(len(requests), count)

            local = branch.request(SOCKET, advanced, witness=reached)
            installed_again = self.desk.deliver(branch, local)
            self.assertEqual(installed_again.status, "installed")
            self.assertEqual(requests[-1].relation, reached.relation)
            self.assertEqual(branch.certificate(SOCKET), reached)
            self.assertEqual(len(branch.receipts(SOCKET)), 2)
