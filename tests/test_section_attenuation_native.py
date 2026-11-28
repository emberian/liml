"""Exercise the native worker's word protocol across public section handoffs."""
import unittest

from cake.word_worker import WordWorker


class AttenuationWire(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = WordWorker("sectionViewWorker", "SECTION_VIEW_WORKER", [39, 1])
        cls.addClassCleanup(cls.worker.close)

    def test_install_attenuate_then_query_the_emitted_child(self):
        parent, child = 2 ** 97 + 13, 2 ** 111 + 7
        # Install one paid true support with token 67, then publish a zero
        # origin alias and a path at index 5 carrying the zero label.
        installed = self.worker.exchange([2, parent, 1, 1, 1, 1, 67, 2, 1, 67, 0, 1, 67, 1, 5, 0])
        self.assertEqual(installed, [1, parent, 3, 1, 0, 1, 5, 0])

        # Two step grants consult the same parent path. Only the first grant
        # matches its expected label. The trace retains both calls.
        methods = [4, 1, 3, 2, 4]
        rule = [child, parent, 1, 1, 0, 9, 2, 12, 5, 0, parent, 13, 5, 1, 23]
        reply = self.worker.exchange([3, *methods, 1, *installed[1:], 1, *rule])
        table = [1, child, 3, 1, 9, 1, 12, parent]
        trace = [5, 1, parent, 0, 2, parent, 0, 3, parent, 0, 4, parent, 5, 4, parent, 5]
        self.assertEqual(reply, [1, *table, *trace])
        released = reply[1:1 + len(table)]
        for query, expected in (
            ([0, 0, 0], [1, 1, child]),
            ([1, parent, 0], [1, 0]),
            ([2, child, 0], [1, 3]),
            ([3, child, 0], [1, 1, 9]),
            ([4, child, 12], [1, 1, parent]),
            ([4, child, 13], [1, 0, 0]),
        ):
            with self.subTest(query=query):
                self.assertEqual(self.worker.exchange([1, *released, *query]), expected)

    def test_slot_only_roster_stops_on_satisfaction_or_exhaustion(self):
        rows = [2, 14, 0, 0, 0, 0, 17, 0, 0, 0, 0]
        def select(name):
            return [11, name, 0, 0, 0, 0, 0]
        child = [1, 1, 11, 0, 0, 0, 0]
        for source, expected in (
            (14, [*child, 1, 0, 0, 0]),
            (17, [*child, 2, 0, 0, 0, 0, 1, 0]),
            (18, [2, 3, 0, 0, 0, 0, 1, 0, 0, 2, 0]),
        ):
            with self.subTest(source=source):
                self.assertEqual(self.worker.exchange([3, 1, 0, *rows, 1, *select(source)]), expected)

    def test_malformed_packets_and_denied_rules(self):
        parent = [1, 7, 2, 0, 0, 0]
        rule = [5, 7, 1, 0, 0, 0, 0]
        packet = [3, 2, 1, 2, *parent, 1, *rule]
        self.assertEqual(self.worker.exchange([3, 1, 1, *parent, 1, *rule]), [2, 0])
        self.assertEqual(self.worker.exchange([3, 2, 1, 2, *parent, 2, *rule, *rule]), [2, 0])
        self.assertEqual(self.worker.exchange([3, 0, 0, 0]), [1, 0, 0])
        for invalid in (
            packet[:-1],
            [*packet, 0],
            [3, 2, 1, 1, *parent, 1, *rule],
            [3, 1, 5, 0, 0],
            [3, 2, 1, 2, *parent, 1, 5, 7, 2, 0, 0, 0, 0],
            [3, 2, 1, 2, *parent, 1, 5, 7, 1, 0, 9, 0, 0],
        ):
            with self.subTest(invalid=invalid):
                self.assertEqual(self.worker.exchange(invalid), [0])
