"""A public contract constrains future offers at each reached world."""
import unittest

from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.interaction_contract import InteractionContract
from runtime.interaction_machine import Mounted, reply_words
from runtime.vat import Refused


# Two different replies can reach the right port. Redirecting just tag 3
# keeps the same reachable offer vocabulary while changing the dialogue.
ASK = (10, 1, 3, 8, 0, 3, 1, 5, 0)
LEFT = (20, 0, 0)
RIGHT = (21, 1, 0)
ALTERNATIVE = (22, 1, 0)
LOOP = (33, 1, 1, 7, 0)


def branching_contract():
    return InteractionContract((
        ((ASK, (1, 2, 2)),),
        ((LEFT, ()), (ALTERNATIVE, ())),
        ((RIGHT, ()), (ALTERNATIVE, ())),
    ))


class PublicInteractionContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = CheckedResidentMachine()
        cls.addClassCleanup(cls.worker.close)

    def mount(self, source):
        return Mounted.install("desk", {"resident": source, "wires": [], "entry": 0},
                               self.worker.exchange)

    def branch(self, tag_three_next):
        return self.mount([[10, "event", [[8, 0, 1], [3, 1, tag_three_next], [5, 0, 2]]],
                           [20, "signal", []], [21, "event", []]])

    def test_same_flat_surface_can_violate_one_conditional_future(self):
        contract = branching_contract()
        good, wrong = self.branch(2), self.branch(1)
        flat = InteractionContract.uniform((ASK, LEFT, RIGHT))
        self.assertTrue(flat.accepts(good, 0))
        self.assertTrue(flat.accepts(wrong, 0))
        self.assertTrue(contract.accepts(good, 0))
        self.assertIsNone(contract.counterexample(good, 0))
        self.assertFalse(contract.accepts(wrong, 0))
        failure = contract.counterexample(wrong, 0)
        self.assertEqual((failure.trace, failure.world, failure.pc, failure.offer),
                         (((ASK, 3),), 2, 1, LEFT))

        # Replay that witness through the actual process, then ask about
        # its reached control in the reported and in a compatible world.
        ticket = wrong.ticket("station")
        self.assertTrue(wrong.consume(reply_words(ticket, 3, [42]), ticket, "event"))
        self.assertEqual((wrong.pc, wrong.offer), (failure.pc, failure.offer))
        self.assertFalse(contract.accepts(wrong, failure.world))
        self.assertTrue(contract.accepts(wrong, 1))

    def test_cycle_checks_the_control_and_the_public_world(self):
        resident = self.mount([[33, "event", [[7, 0, 0]]]])
        twice = InteractionContract((((LOOP, (1,)),), ((LOOP, (2,)),), ((LEFT, ()),)))
        failure = twice.counterexample(resident, 0)
        self.assertEqual((failure.trace, failure.world, failure.pc, failure.offer),
                         (((LOOP, 7), (LOOP, 7)), 2, 0, LOOP))
        forever = InteractionContract((((LOOP, (1,)),), ((LOOP, (0,)),)))
        self.assertIsNone(forever.counterexample(resident, 0))

    def test_advance_alternatives_and_complete_message_shape_survive_encoding(self):
        original = branching_contract()
        restored = InteractionContract.from_words(original.words())
        self.assertEqual(restored.words(), original.words())
        self.assertEqual(restored.advance(0, (*ASK, 8, 0)), 1)
        self.assertEqual(restored.advance(0, (*ASK, 3, 1, 42)), 2)
        terminal = self.mount([[22, "event", []]])
        self.assertTrue(restored.accepts(terminal, 1))
        self.assertTrue(restored.accepts(terminal, 2))

        for world, message in ((0, (*ASK, 99, 0)), (0, (*ASK, 3, 0)),
                               (0, (*ASK, 3, 1, 42, 43)), (1, (*ASK, 8, 0)),
                               (1, (*LEFT, 8, 0))):
            with self.subTest(world=world, message=message), self.assertRaises(Refused):
                restored.advance(world, message)
        for words in (original.words()[:-1], (*original.words(), 0)):
            with self.subTest(words=words), self.assertRaises(Refused):
                InteractionContract.from_words(words)
