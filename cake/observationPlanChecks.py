"""Exercise observation-plan word framing and semantics through the native worker."""

import unittest

from cake.word_worker import WordWorker


def block(words):
    return [len(words), *words]


def rows(*entries):
    return [len(entries), *(word for entry in entries for word in block(entry))]


class ObservationPlanChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = WordWorker("observationPlanWorker", "OBSERVATION_PLAN_WORKER", [42, 1])
        cls.addClassCleanup(cls.worker.close)

    def test_leaf_contains_every_common_rank(self):
        table = rows([3, 7, 3], [7, 9, 3])
        for ranks, expected in (([3, 7], [1, 2, 0, 0, 0, 0]), ([3], [0]), ([7, 3], [0])):
            with self.subTest(ranks=ranks):
                leaf = [1, 0, *block(ranks)]
                self.assertEqual(self.worker.exchange([1, 1, *table, *leaf, 0, 0]), expected)

    def test_partial_distinguishes_absence_from_refusal(self):
        table = rows([], [7])
        # Single-node plan returns the empty rank list with zero reads.
        empty_plan = [1, 0, 0, 0, 0]
        for present, report, mask, trace in (
            ([], [1, 0], 0, [0]),
            ([0], [1, 1, 0, 0], 0, [1, 0, 0]),
            ([0], [1, 1, 0, 0], 1, [0]),
            ([0, 1], [0], 0, [0]),
        ):
            with self.subTest(present=present, mask=mask):
                payload = [1, *table, *block(present), *empty_plan]
                self.assertEqual(self.worker.exchange([4, *payload]), report)
                self.assertEqual(self.worker.exchange([6, *payload, mask]), trace)

    def test_adaptive_trace_in_inspection_order(self):
        table = rows([], [7], [8], [8])
        # Rows 0..2 are leaves. Row 3 asks bit 0, row 4 asks bit 1 first.
        nodes = [5, 0, 0, 0, 1, 7, 0, 1, 8, 1, 0, 0, 1, 1, 1, 3, 2]
        payload = [2, *table, *nodes, 4, 2]
        self.assertEqual(self.worker.exchange([1, *payload]), [1, 4, 0, 2, 1, 2, 2, 1, 2, 1])
        self.assertEqual(self.worker.exchange([3, *payload, 1]), [1, 1, 2, 1, 0, 0, 1])
        self.assertEqual(self.worker.exchange([3, *payload, 2]), [1, 2, 1, 1, 1])

    def test_adversary_choices_for_the_lower_bound(self):
        table = rows([1], [1], [], [1])
        # Only mask 2 selects a hard child for each possible first question.
        for adversary, expected in ((2, [1]), (3, [0]), (0, [0])):
            with self.subTest(adversary=adversary):
                proof = rows([1, adversary, 0, 1, 2, 3])
                self.assertEqual(self.worker.exchange([2, 2, *table, 2, *proof]), expected)
        for present, expected in (([0, 2], [1]), ([0, 1], [0])):
            with self.subTest(present=present):
                self.assertEqual(self.worker.exchange([5, 2, *table, *block(present), 1, 0]),
                                 expected)

    def test_malformed_frames_leave_the_worker_ready(self):
        singleton = [1, 0, *rows([]), 1, 0, 0, 0, 0]
        for words in ([], [0, 7], singleton[:-1], singleton + [0], [1, 0, *rows([]), 1, 9, 0, 0]):
            with self.subTest(words=words):
                self.assertEqual(self.worker.exchange(words), [])
        self.assertEqual(self.worker.exchange(singleton), [1, 1, 0, 0])


if __name__ == "__main__":
    unittest.main()
