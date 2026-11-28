"""Reopen a real mounted resident through a sleeping event subscription."""
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.interaction_machine import reply_words
from runtime.interaction_net import InteractionNet


class DemandResidual(unittest.TestCase):
    def test_one_latest_occurrence_cannot_recover_a_compiled_resident(self):
        gate = self.enterContext(CheckedRouting())
        machine = self.enterContext(CheckedResidentMachine())
        graph = InteractionNet(lambda _: True, admission=gate, machine=machine.exchange)
        graph.source("visible", "bool")
        graph.source("click", "words", mode="event")
        graph.demand("listener", "click", listeners=["interest"])
        graph.mount("reader", [[10, "event", [[3, 1, 1]]],
                               [10, "event", [[3, 1, 2]]], [11, "event", []]])
        graph.connect("visible", "listener", "interest")
        graph.connect("listener", "reader", "event")

        def flush():
            while graph.pending():
                graph.advance()

        def send_click():
            graph.publish("click", reply_words(graph.value("reader"), 3, [42]))
            flush()

        # The external source is allowed to emit while the viewport is closed.
        send_click()
        send_click()
        graph.publish("visible", True)
        flush()
        self.assertEqual(graph.machine_state("reader")["pc"], 0)
        send_click()
        self.assertEqual(graph.machine_state("reader")["pc"], 1)
        self.assertEqual(graph.value("reader")[0], 10)
        send_click()
        self.assertEqual(graph.machine_state("reader")["pc"], 2)
        self.assertEqual(graph.value("reader")[0], 11)

        # The native core can replay an explicitly retained typed transcript.
        # The outer graph ticket is separate and is renewed after each step.
        code = [3, 10, 1, 1, 3, 1, 1, 10, 1, 1, 3, 1, 2, 11, 1, 0]
        row = [10, 1, 1, 3, 1, 3, 1, 42]
        self.assertEqual(machine.exchange([5, 0, *code, 1, *row]), [1, 1])
        self.assertEqual(machine.exchange([5, 0, *code, 2, *row, *row]), [1, 2])
        self.assertEqual(machine.exchange([6, 0, *code, 1, 0, *row, 2, *row, *row]),
                         [0, 1, 1, 2])


if __name__ == "__main__":
    unittest.main()
