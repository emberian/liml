"""Private wire state and receiver authority on shipped resident continuations."""
from dataclasses import replace
import unittest

from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.interaction_machine import Mounted, ReplayRefused, reply_words
from runtime.interaction_package import EnvelopedPackage, ReplayStages, ResidentPackage, decode_package
from runtime.vat import Refused


def recipe():
    # A 2 × 2 × 3 product. The outer wire masks the two inner labels for
    # its first two controls and reveals them after the next delivery.
    source = [[10, "event", [[5, 1, pc], [6, 1, 1 - pc]]] for pc in range(2)]
    inner = [[[10, 20 + pc, [[7, 5, 1 - pc], [8, 6, pc]]]] for pc in range(2)]
    outer = [
        [[20 + inner_pc, 99 if pc < 2 else 160 + inner_pc,
          [[9, 7, min(pc + 1, 2)], [10, 8, min(pc + 1, 2)]]]
         for inner_pc in range(2)]
        for pc in range(3)
    ]
    return {"entry": 1, "resident": source, "wires": [inner, outer]}


class InteractionPackage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sender = CheckedResidentMachine()
        cls.addClassCleanup(cls.sender.close)
        cls.receiver = CheckedResidentMachine()
        cls.addClassCleanup(cls.receiver.close)

    def deliver(self, resident, tag, word):
        ticket = resident.ticket("station")
        self.assertTrue(resident.consume(reply_words(ticket, tag, [word]), ticket, "event"))

    def capture(self, tag):
        options = recipe()
        resident = Mounted.install("sender", options, self.sender.exchange)
        self.deliver(resident, tag, 42)
        return ResidentPackage.capture(resident, options)

    def test_sibling_archives_keep_different_private_residuals(self):
        left, right = self.capture(9), self.capture(10)
        self.assertEqual(left.offers, right.offers)
        self.assertEqual(left.offers, (left.offer, left.offer))
        self.assertNotEqual(left.history, right.history)
        self.assertEqual((left.pc, right.pc), (10, 1))
        self.assertEqual(left.coordinates(left.pc), (1, (1, 1)))
        self.assertEqual(right.coordinates(right.pc), (0, (0, 1)))

        for archive, next_pc, next_label in ((left, 8, 160), (right, 5, 161)):
            with self.subTest(saved=archive.pc):
                parcel = ResidentPackage.from_words(archive.words())
                self.assertEqual(parcel, archive)
                resumed = parcel.restore("receiver", self.receiver.exchange,
                                         allowed=[(6, parcel.history[0])])
                self.assertEqual(ResidentPackage.capture(resumed, parcel.options), archive)
                self.deliver(resumed, 9, 73)
                self.assertEqual((resumed.pc, resumed.offer[0]), (next_pc, next_label))

    def test_receiver_audits_issuing_control_and_payload(self):
        parcel = self.capture(9)
        message, = parcel.history
        for allowed in ([], [(parcel.pc, message)], [(6, (*message[:-1], 43))]):
            with self.subTest(grants=allowed):
                with self.assertRaises(ReplayRefused) as failure:
                    parcel.restore("receiver", self.receiver.exchange, allowed=allowed)
                self.assertEqual((failure.exception.offset, failure.exception.pc, failure.exception.reason),
                                 (0, 6, 2))

    def test_package_codec_and_replay_bind_the_whole_declaration(self):
        parcel = self.capture(9)
        words = parcel.words()
        duplicated = replace(parcel, signature=(parcel.signature[0], *parcel.signature))
        for bad in (words[:-1], (*words, 0), duplicated.words()):
            with self.subTest(length=len(bad)), self.assertRaises(Refused):
                ResidentPackage.from_words(bad)

        # These packets parse canonically. One omits a compiled offer and
        # the other claims the sibling PC with the identical public offer.
        for changed in (replace(parcel, signature=(parcel.offer,)), replace(parcel, pc=1)):
            with self.subTest(pc=changed.pc, offers=len(changed.signature)):
                parsed = ResidentPackage.from_words(changed.words())
                with self.assertRaises(Refused):
                    parsed.restore("receiver", self.receiver.exchange, allowed=[(6, parcel.history[0])])

    def test_envelop_restored_state_then_readmit_both_histories(self):
        parcel = self.capture(9)
        allowed = [(6, parcel.history[0])]
        wrapper = [[[label, 1000 + label + 200 * pc, [[19, 9, pc], [20, 10, 1]]]
                    for label in (99, 160, 161)] for pc in range(2)]
        envelope, mounted = parcel.envelop("wrapped", self.sender.exchange, [wrapper], allowed=allowed)
        self.assertEqual((mounted.entry, mounted.pc, mounted.offer[0]), (20, 20, 1099))

        # Start from the original source and compile all three wires in one pass.
        # The wrapped historical event keeps the new outer control at zero.
        options = recipe()
        options["wires"].append(wrapper)
        direct = Mounted.install("direct", options, self.receiver.exchange)
        self.deliver(direct, 19, 42)
        self.assertEqual((direct.code, direct.pc, direct.offer), (mounted.code, mounted.pc, mounted.offer))
        with self.assertRaises(Refused):
            envelope.capture(direct)  # same current state, different archive boundary

        self.deliver(direct, 20, 73)
        self.deliver(mounted, 20, 73)
        self.assertEqual((direct.pc, direct.offer), (mounted.pc, mounted.offer))
        record = envelope.capture(mounted)
        outer = [(20, mounted.history[0])]
        archive = EnvelopedPackage.from_words(record.words())
        self.assertEqual(archive, record)
        restored = archive.restore("new station", self.receiver.exchange, inner_allowed=allowed, outer_allowed=outer)
        self.assertEqual((restored.pc, restored.offer), (11, direct.offer))
        self.assertEqual(archive.coordinates(restored.pc), (0, (1, 2, 1)))

        # Both halves are valid separately, and the sibling has the same
        # public offer. Its reached PC cannot launch this outer journal.
        sibling = self.capture(10)
        spliced = EnvelopedPackage.from_words(replace(archive, inner=sibling).words())
        with self.assertRaisesRegex(Refused, "audited inner"):
            spliced.restore("new station", self.receiver.exchange,
                            inner_allowed=[(6, sibling.history[0])], outer_allowed=outer)

        for inner_grants, outer_grants, denied_pc in (([], outer, 6), (allowed, [], 20)):
            with self.subTest(denied_pc=denied_pc):
                with self.assertRaises(ReplayRefused) as failure:
                    archive.restore("new station", self.receiver.exchange,
                                    inner_allowed=inner_grants, outer_allowed=outer_grants)
                self.assertEqual((failure.exception.offset, failure.exception.pc, failure.exception.reason),
                                 (0, denied_pc, 2))

    def test_dispatch_and_typed_grants_preserve_stage_boundaries(self):
        parcel = self.capture(9)
        message = list(parcel.history[0])
        grants = ReplayStages.pair([(6, message)], [])
        message[-1] += 1
        self.assertEqual(grants.inner, ((6, parcel.history[0]),))
        envelope, live = parcel.envelop("wrapped", self.sender.exchange, [], allowed=grants.inner)
        for package in (parcel, envelope):
            self.assertEqual(decode_package(package.words()).words(), package.words())
        restored = envelope.restore("receiver", self.receiver.exchange, allowed=grants)
        self.assertEqual((restored.entry, restored.offer), (live.entry, live.offer))
        with self.assertRaises(Refused):
            parcel.restore("receiver", self.receiver.exchange, allowed=grants)
        with self.assertRaises(Refused):
            envelope.restore("receiver", self.receiver.exchange, allowed=grants.inner)
        with self.assertRaises(Refused):
            envelope.restore("receiver", self.receiver.exchange, allowed=grants, outer_allowed=[])
