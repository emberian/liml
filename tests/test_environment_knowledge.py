"""Interpretation of every row in a granted finite predicate table."""
import unittest
from unittest.mock import patch

from runtime.environment_knowledge import PARTIAL_BOOL, PROFILE
from runtime.environment_store import _cut_reader
from runtime.environment_queries import QueryNetwork
from runtime.language import NativeKernel
from runtime.operation_program import encode_value
from runtime.resident import Store
from runtime.vat import Refused


class KnowledgeCut(unittest.TestCase):
    def setUp(self):
        self.store = Store(':memory:', 11, NativeKernel())
        self.addCleanup(self.store.close)
        self.subject = ('Pair', 'Nat', 'Bool')
        self.graph = QueryNetwork(self.store.kernel, {'peek': [self.subject, PARTIAL_BOOL]}, [])

    def method(self, root=71, method=5):
        return {'query': 'peek', 'knowledge': {'root': root, 'method': method}}

    def test_gap_row_true_false_and_withdrawal_are_distinct(self):
        keys = [(2, False), (5, True), (11, True)]
        a, b, c = map(lambda v: encode_value(self.subject, v), keys)
        self.store.turn({'op': 'publish', 'root': 71, 'entries': [[5, c, 1], [5, a, 0], [7, b, 82]]})
        read, reads = _cut_reader(self.store, self.graph, [self.method()], None)
        with patch.object(self.store, 'one', wraps=self.store.one) as lookup:
            answers = [read('peek', value) for value in keys]
        self.assertEqual(lookup.call_count, 1)
        self.assertEqual([a.value for a in answers], [(True, False), (False, False), (True, True)])
        self.assertEqual([a.origin[-3:] for a in answers], [(a, 0, 1), (b, 1, 0), (c, 1, 2)])
        self.assertEqual(answers[0].origin[:4], (PROFILE, 11, 71, 5))
        self.assertEqual(reads, [('peek', v) for v in keys])
        withheld, _ = _cut_reader(self.store, self.graph, [], None)
        self.assertIsNone(withheld('peek', keys[1]))
        empty, _ = _cut_reader(self.store, self.graph, [self.method(method=8)], None)
        self.assertEqual(empty('peek', keys[0]).value, (False, False))

    def test_unavailable_or_ill_typed_publication_cannot_close_a_negative_read(self):
        good = encode_value(self.subject, (5, False))
        wrong = encode_value(('Pair', 'Nat', 'Nat'), (20, 2))
        self.store.turn({'op': 'publish', 'root': 72, 'entries': [[5, good, 1], [5, wrong, 0]]})
        self.store.turn({'op': 'publish', 'root': 73, 'entries': [[5, good, 2]]})
        for root, error in [(71, 'existing immutable table'), (72, 'Bool'), (73, 'Bool')]:
            with self.subTest(root=root):
                read, _ = _cut_reader(self.store, self.graph, [self.method(root)], None)
                with self.assertRaisesRegex(Refused, error):
                    read('peek', (0, False))
        with self.assertRaisesRegex(Refused, 'duplicate receiving query'):
            _cut_reader(self.store, self.graph, [self.method(), ['peek', [0, False], 71, 0]], None)

    def test_interpreting_one_table_at_another_argument_type_changes_the_origin(self):
        self.store.turn({'op': 'publish', 'root': 71, 'entries': [[5, 0, 1]]})
        numeric = QueryNetwork(self.store.kernel, {'peek': ['Nat', PARTIAL_BOOL]}, [])
        first, _ = _cut_reader(self.store, self.graph, [self.method()], None)
        second, _ = _cut_reader(self.store, numeric, [self.method()], None)
        pair, number = first('peek', (0, False)), second('peek', 0)
        self.assertEqual(pair.value, number.value)
        self.assertNotEqual(pair.origin[4], number.origin[4])
        self.assertEqual(pair.origin[5:], number.origin[5:])


if __name__ == '__main__':
    unittest.main()
