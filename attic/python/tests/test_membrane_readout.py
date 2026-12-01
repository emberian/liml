"""Observe explicit absence, full logical subjects and sparse incremental readout."""
import unittest
from unittest.mock import patch

from runtime import membrane_channels, membrane_program
from runtime.language import NativeKernel
from runtime.membrane_readout import evaluate
from runtime.resident import Store


class MembraneReadout(unittest.TestCase):
    def setUp(self):
        self.store = Store(":memory:", 5, NativeKernel())
        self.addCleanup(self.store.close)

    def issue(self, channel, selector, root, entries, after, ticket):
        self.store.publish(root, entries)
        membrane_channels.publish(self.store, dict(op="publish-channel", channel=channel, expected=after, root=root))
        question = dict(caller=12, branch=4, slot=channel, world=5, channel=channel,
                        method=selector[0], arg=selector[1])
        return membrane_channels.read(self.store, dict(op="read-channel", question=question, after=after, ticket=ticket))

    def test_ticket_change_and_absence_preserve_an_independent_read(self):
        program = [
            {"ask": dict(world=9, root=11, method=7, arg=1)},
            {"ask": dict(world=9, root={"field": [0, "slot"]}, method=8, arg=2)},
            {"ask": dict(world=5, root=25, method=6, arg=3)},
            {"put": dict(key=4, version=0, value={"field": [2, "answer"]}, cite=[2])},
        ]
        first = self.issue(41, [7, 1], 31, [[7, 1, 0]], 0, 51)
        held = self.issue(42, [8, 2], 32, [[8, 2, 1]], 0, 61)
        self.store.publish(25, [[6, 3, 33]])
        independent = self.store.answer([12, 4, 71, 5, 25, 6, 3])
        address = [9, 11, 7, 1]
        bindings = [{"live": dict(world=5, channel=41)},
                    {"held": dict(subject=[9, 51, 8, 2], offer=held)}, {"frozen": independent}]

        def view(offer, previous=None):
            return evaluate(self.store, program, bindings, [dict(subject=address, offer=offer), None, None],
                            previous=previous, changed_index=0 if previous is not None else None)

        original = view(first)
        self.assertEqual((original["status"], original["value"]), ("ready", 33))
        second = self.issue(41, [7, 1], 31, [[7, 1, 0]], 1, 52)
        with patch.object(membrane_program, "read_at", wraps=membrane_program.read_at) as read_at, \
                patch.object(self.store.kernel, "admits", wraps=self.store.kernel.admits) as admits:
            changed = view(second, original)
        self.assertEqual([call.args[-1] for call in read_at.call_args_list], [1])
        self.assertEqual([call.args[1] for call in admits.call_args_list], [second["row"], held["row"]])
        self.assertEqual((changed["status"], changed["index"]), ("frozen-mismatch", 1))
        self.assertEqual(changed["subjects"][1], [9, 52, 8, 2])
        self.assertEqual(changed["observations"], [second["row"], None, independent])
        self.assertEqual(changed, view(second))

        absent = self.issue(41, [7, 1], 33, [], 2, 53)
        lost = view(absent, changed)
        self.assertEqual((lost["status"], lost["index"], lost["generation"]), ("absent", 0, 3))
        self.assertEqual(lost["subjects"], [address, None, independent[3:7]])
        self.assertEqual(lost["observations"], [None, None, independent])
        self.assertEqual(lost["blockers"][1], dict(status="dependency", missing=[0]))
        self.assertNotIn("value", lost)
        self.assertEqual(lost, view(absent))

        self.assertEqual(view(self.issue(41, [7, 1], 31, [[7, 1, 0]], 3, 54), lost)["status"], "frozen-mismatch")
        with self.assertRaises(ValueError):
            view(dict(absent, root=31))

    def test_frozen_local_issuance_and_unread_citation(self):
        program = [{"ask": dict(world=5, root=21, method=4, arg=1)},
                   {"put": dict(key=2, version=0, value=12, cite=[0])}]
        self.store.publish(21, [[4, 1, 0]])
        row = self.store.answer([12, 4, 81, 5, 21, 4, 1])
        ready = evaluate(self.store, program, [{"frozen": row}], [None])
        swapped = self.store.answer([12, 4, 82, 5, 21, 4, 1])
        with patch.object(membrane_program, "output", wraps=membrane_program.output) as output:
            changed = evaluate(self.store, program, [{"frozen": swapped}], [None], previous=ready, changed_index=0)
        output.assert_not_called()
        self.assertEqual((changed["value"], changed["citations"]), (12, [swapped]))
        with self.assertRaises(ValueError):
            evaluate(self.store, program, [{"frozen": [*row[:7], 800]}], [None])
