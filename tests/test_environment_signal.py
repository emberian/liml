"""A consumer's live proof includes exactly its reached producers at this cut."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_family import policy
from examples.scoped_operation import call, var
from runtime import environment_signal, environment_store, section_view
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram, encode_value
from runtime.resident import Store
from runtime.vat import ExpiredCut, Refused


class EnvironmentSignal(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.store = Store(Path(tmp.name) / 'vat.sqlite', 1, NativeKernel(native_worker()))
        self.addCleanup(self.store.close)

    def turn(self, op, **fields):
        return self.store.turn(dict(op=op, **fields))

    def start(self, branch, source, root, argument, cut, **fields):
        return self.turn('start-environment-query', branch=branch, source=source, query=root,
                         argument=argument, cut=cut, **fields)

    def bind(self, name, argument, branch):
        return {'query': name, 'argument': argument,
                'signal': self.turn('pin-environment-query', branch=branch)}

    def test_paid_fallback_refreshes_without_rebinding_and_unreached_producer_is_irrelevant(self):
        # Stage zero withholds the producer's own computation. Reading a signal never steps it.
        fixed = OperationProgram.compile({'x': 'Nat'}, {}, 'Bool', {'return': True}).source()
        source = {'leaves': {}, 'programs': [['paid', fixed]]}
        producer = self.start(10, source, 'paid', 3, [], stage=0)
        producer_pin = self.bind('inspect', [5, 19], 10)
        unused = self.start(11, {'leaves': {'x': ['Nat', 'Bool']}, 'programs': []}, 'x', 4, [])
        unused_pin = self.bind('inspect', [5, 20], 11)
        arg = ('Pair', 'Nat', 'Nat')
        methods = {'inspect': [arg, 'Bool']}
        program = OperationProgram.compile({'i': arg}, methods, 'Bool',
                    call('inspect', var('i'), 'first', {'if': [var('first'),
                         call('inspect', {'pair': [5, 37]}, 'second', {'return': var('second')}),
                         {'return': False}]}))
        client = {'leaves': methods, 'programs': [['decide', program.source()]]}
        # A different exact address of the same method is paid by a table.
        self.turn('publish', root=40, entries=[[0, encode_value(arg, [5, 37]), 1]])
        waiting = self.start(20, client, 'decide', [5, 19],
                             [producer_pin, unused_pin, ['inspect', [5, 37], 40, 0]])
        self.assertEqual(waiting['status'], 'pending')
        consumer_pin = self.bind('upstream', 6, 20)
        outer = self.start(30, {'leaves': {'upstream': ['Nat', 'Bool']}, 'programs': []},
                           'upstream', 6, [consumer_pin])
        self.assertEqual(outer['status'], 'pending')
        self.assertEqual(self.turn('inspect-environment-query', branch=10)['ticket'], producer['ticket'])
        self.turn('renew-environment-query', branch=10, ticket=producer['ticket'], stage=1, cut=[])
        with self.assertRaisesRegex(ExpiredCut, 'evidence changed'):
            self.turn('pin-environment-query', branch=30)
        current = self.turn('refresh-environment-query', branch=20, ticket=waiting['ticket'])
        outer = self.turn('refresh-environment-query', branch=30, ticket=outer['ticket'])
        self.assertIs(current['value'], True)
        self.assertIs(outer['value'], True)
        self.assertEqual(self.bind('upstream', 6, 20), consumer_pin)
        premise = self.turn('resolve-environment-query', branch=30, ticket=outer['ticket'], reference=outer['proof'])
        self.assertEqual(premise['origin'][0], environment_signal.TAG)
        self.assertEqual(premise['origin'][-2:], [current['statement'], current['proof']])
        # With one producer rebound at the unused address, the other path still certifies.
        self.turn('publish', root=41, entries=[[0, 4, 0]])
        self.turn('renew-environment-query', branch=11, ticket=unused['ticket'], cut=[['x', 4, 41, 0]])
        self.assertEqual(self.bind('upstream', 6, 20), consumer_pin)
        self.assertEqual(self.turn('refresh-environment-query', branch=30, ticket=outer['ticket'])['proof'],
                         outer['proof'])

    def test_producer_settles_after_read_and_before_parent_commit(self):
        decide = OperationProgram.compile({'x': 'Nat'}, {}, 'Bool', {'return': True}).source()
        pending = self.start(10, {'leaves': {}, 'programs': [['decide', decide]]}, 'decide', 1, [], stage=0)
        cut = [self.bind('inspect', 3, 10)]
        candidate = environment_store._candidate

        def overtake(store, request, previous):
            result = candidate(store, request, previous)
            if request['branch'] == 11:
                self.assertEqual(result['result']['status'], 'pending')
                self.turn('renew-environment-query', branch=10, ticket=pending['ticket'], cut=[], stage=1)
            return result

        source = {'leaves': {'inspect': ['Nat', 'Bool']}, 'programs': []}
        with patch.object(environment_store, '_candidate', overtake), self.assertRaisesRegex(ExpiredCut, 'evidence changed'):
            self.start(11, source, 'inspect', 3, cut)
        self.assertIsNone(self.store.one('SELECT state FROM branches WHERE id=?', '11'))
        self.assertIs(self.start(11, source, 'inspect', 3, cut)['value'], True)

    def test_rewire_cycle_and_changed_then_restored_interpretation(self):
        graph = {'leaves': {'x': ['Nat', 'Bool']}, 'programs': []}
        self.turn('publish', root=8, entries=[[0, 1, 1]])
        direct = [['x', 1, 8, 0]]
        first = self.start(10, graph, 'x', 1, direct)
        self.start(11, graph, 'x', 2, [self.bind('x', 2, 10)])
        second = self.bind('x', 1, 11)
        with self.assertRaisesRegex(ExpiredCut, 'cycle'):
            self.turn('renew-environment-query', branch=10, ticket=first['ticket'], cut=[second])
        self.assertEqual(first['ticket'], self.turn('inspect-environment-query', branch=10)['ticket'])
        with self.assertRaisesRegex(Refused, 'result type'):
            self.start(12, {'leaves': {'x': ['Nat', 'Nat']}, 'programs': []}, 'x', 1, [second])
        changed = self.turn('renew-environment-query', branch=10, ticket=first['ticket'], cut=[])
        restored = self.turn('renew-environment-query', branch=10, ticket=changed['ticket'], cut=direct)
        self.assertEqual(first['proof'], restored['proof'])
        with self.assertRaisesRegex(ExpiredCut, 'interpretation'):
            self.turn('pin-environment-query', branch=11)

    def test_reached_grant_is_rechecked_through_two_signals_at_protected_regraft(self):
        simple = OperationProgram.compile({'k': 'Nat'}, {}, 'Nat', {'return': var('k')}).source()
        scope = {'setup': [], 'client': {'at': [1, 40], 'program': simple, 'values': {'k': 10}, 'links': {}}}
        owner = self.turn('start-scoped', branch=40, source=scope, replay_policy=policy(), live_policy=policy())
        section_view.save(self.store, 61, {'owner': {'branch': 40, 'ticket': owner['ticket']}, 'methods': [1]},
                          [[4, 0, None, []]])
        graph = {'leaves': {'member': ['Nat', 'Bool']}, 'programs': []}
        self.start(10, graph, 'member', 4, [{'query': 'member', 'section_view':
                                            {'world': 1, 'root': 61, 'method': 'member'}}])
        self.start(11, graph, 'member', 99, [self.bind('member', 99, 10)])
        outcome = ('Pair', 'Bool', 'Nat')
        write = OperationProgram.compile({'index': 'Nat'}, graph['leaves'], outcome,
                    call('member', var('index'), 'ok', {'return': {'pair': [var('ok'), 23]}}))
        guarded = self.start(12, dict(graph, programs=[['write', write.source()]]),
                             'write', 6, [self.bind('member', 6, 11)])
        self.assertEqual(list(guarded['value']), [True, 23])
        self.turn('publish-history', root=50, events=[], edges=[])
        for actor in (51, 52):
            self.turn('start', branch=actor, program=[{'stage': {'history': 50, 'level': 0, 'group': 0,
                      'quantifier': 'all', 'key': actor, 'query': 12, 'cite': []}}, {'regraft': {}}])
            self.turn('grant', branch=actor, key=actor)
            self.assertEqual(self.turn('tick', branch=actor)['op'], 'stage')
        self.assertEqual(self.turn('tick', branch=51)['target']['value'], 23)
        self.turn('set-scoped-authority', branch=40, ticket=owner['ticket'],
                  replay_policy=policy(), live_policy=policy())
        self.assertEqual(self.turn('tick', branch=52)['reason'], 'query-revoked')
        self.assertIsNone(self.turn('target', key=52))
