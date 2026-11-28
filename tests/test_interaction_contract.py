"""A public contract constrains future offers at each reached world."""
from dataclasses import replace
import unittest

from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.interaction_contract import ContractWitness, InteractionContract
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

    def test_cyclic_relation_is_checked_natively_at_each_root(self):
        resident = self.mount([[33, "event", [[7, 0, 0]]]])
        contract = InteractionContract((((LOOP, (1,)),), ((LOOP, (0,)),), ()))
        sent = []

        def checked(request):
            sent.append(tuple(request))
            return self.worker.exchange(request)

        traced = replace(resident, exchange=checked)
        witness = contract.refinement(traced, 0)
        self.assertIsInstance(witness, ContractWitness)
        self.assertEqual((witness.root, witness.relation), ((0, 0), ((0, 0), (0, 1))))
        self.assertEqual(sent[-1], (7, 0, 0, *resident.code, *contract.words(), 2, 0, 0, 0, 1))
        self.assertTrue(witness.check(traced, 1))
        self.assertFalse(witness.check(traced, 2))
        # Root alone cannot discharge the obligation to return through world 1.
        self.assertFalse(replace(witness, relation=((0, 0),)).check(traced, 0))
        self.assertFalse(replace(witness, relation=(*witness.relation, (9, 0))).check(traced, 0))

    def test_witness_rechecks_new_code_and_the_live_successor(self):
        good, wrong = self.branch(2), self.branch(1)
        witness = branching_contract().refinement(good, 0)
        self.assertTrue(witness.check(good, 0))
        self.assertFalse(witness.check(wrong, 0))
        ticket = good.ticket("station")
        self.assertTrue(good.consume(reply_words(ticket, 3, [42]), ticket, "event"))
        self.assertTrue(witness.check(good, 2))
        self.assertFalse(witness.check(good, 1))

    def test_partial_witness_exposes_only_immediate_gaps_and_conflicts(self):
        contract = branching_contract()
        current = replace(self.branch(2), exchange=lambda _: self.fail("gap inspection called the worker"))
        partial = ContractWitness(contract, (0, 0), ((0, 0), (1, 1), (1, 2), (9, 1), (0, 99)))
        self.assertEqual(partial.gaps(current, 0), (((2, 2),), ((0, 99), (1, 2), (9, 1))))
        self.assertEqual(replace(partial, relation=()).gaps(current, 0), (((0, 0),), ()))
        repaired = replace(partial, relation=((0, 0), (1, 1), (2, 2)))
        self.assertEqual(repaired.gaps(current, 0), ((), ()))

    def test_gap_diagnostics_agree_with_native_decisions_for_partial_relations(self):
        current = self.branch(2)
        contract = branching_contract()
        family = ((0, 0), (1, 1), (2, 2), (1, 2))
        for mask in range(1 << len(family)):
            relation = tuple(pair for i, pair in enumerate(family) if mask & (1 << i))
            witness = ContractWitness(contract, (0, 0), relation)
            with self.subTest(relation=relation):
                self.assertEqual(witness.check(current, 0), witness.gaps(current, 0) == ((), ()))

    def test_missing_or_negative_native_certificate_never_becomes_a_positive_result(self):
        resident = self.mount([[33, "event", [[7, 0, 0]]]])
        contract = InteractionContract.uniform((LOOP,))
        for result, error in (([], RuntimeError), ([1, 0], RuntimeError), ([True], RuntimeError), ([0], Refused)):
            def exchange(request):
                return result if request[0] == 7 else self.worker.exchange(request)

            with self.subTest(result=result), self.assertRaises(error):
                contract.accepts(replace(resident, exchange=exchange), 0)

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
