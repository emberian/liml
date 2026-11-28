import unittest

from cake.replay import native_worker
from calculus.section_view_client import source
from runtime.environment_queries import QueryNetwork
from runtime.language import NativeKernel


class SectionViewClient(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph = QueryNetwork.from_source(NativeKernel(native_worker("vat-worker")), source())

    def start(self, method, argument, answers):
        reads = []

        def read(name, value):
            reads.append((name, value))
            return answers[name, value]

        image = self.graph.start(method, argument, read)
        return image, reads

    def test_roster_uses_only_the_published_slot_and_reading(self):
        for code in range(5):
            with self.subTest(code=code):
                row, reads = self.start("row", 0, {("slot", 0): (True, 83), ("reading", 83): code})
                self.assertEqual(row.value, (True, (83, code)))
                self.assertEqual(reads, [("slot", 0), ("reading", 83)])
        end, reads = self.start("row", 1, {("slot", 1): (False, 0)})
        self.assertEqual(end.value, (False, (0, 0)))
        self.assertEqual(reads, [("slot", 1)])

    def test_details_use_a_granted_handle_including_handle_zero(self):
        no_link, reads = self.start("visit", 83, {("origin", 83): (False, 0)})
        self.assertEqual(no_link.value, (False, 0))
        self.assertEqual(reads, [("origin", 83)])
        waiting, reads = self.start("visit", 83, {("origin", 83): (True, 0), ("details", 0): None})
        self.assertEqual(reads, [("origin", 83), ("details", 0)])
        self.assertEqual(waiting.pending, (("visit", 83), ("details", 0)))
        opened = self.graph.open(waiting.archive())
        new_cut = {("origin", 83): (True, 97), ("details", 97): 61}
        resumed = opened.repair(lambda name, value: new_cut[name, value])
        self.assertEqual(resumed.value, (True, 61))
        self.assertNotIn(("details", 0), resumed.nodes)

    def test_application_admission_is_separate_from_reading_and_details(self):
        hidden, reads = self.start("act", 83, {("reading", 83): 0})
        self.assertEqual((hidden.value, reads), ((False, 0), [("reading", 83)]))
        for decision in [(False, 0), (True, 31), None]:
            with self.subTest(decision=decision):
                action, reads = self.start("act", 83, {("reading", 83): 4, ("app-action", 83): decision})
                self.assertEqual(reads, [("reading", 83), ("app-action", 83)])
                self.assertEqual(action.value, decision)
                if decision is None:
                    self.assertEqual(action.pending, (("act", 83), ("app-action", 83)))
