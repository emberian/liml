"""An old conditional derivation never supplies an unadmitted live observation."""
from copy import deepcopy
import unittest

from cake.replay import native_worker
from examples.environment_queries import source
from runtime.environment_queries import QueryNetwork
from runtime.language import NativeKernel
from runtime.vat import Refused


class QueryAdmission(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.network = QueryNetwork.from_source(NativeKernel(native_worker()), source())
        db = {("depot", 1): 10, ("manifest", 10): (7, 301), ("price", 7): 42, ("permit", 301): True}
        cls.old = cls.network.start("desk", 1, lambda op, arg: db[(op, arg)]).archive()

    def test_receiver_checks_edges_and_rejects_unused_statements(self):
        wrong = deepcopy(self.old)
        root = wrong["nodes"][-1]
        root["calls"] = list(reversed(root["calls"]))
        with self.assertRaisesRegex(Refused, "actual pending call"):
            self.network.open(wrong)
        extraneous = deepcopy(self.old)
        extraneous["nodes"].append(dict(name="price", input=11, value=1, calls=[]))
        with self.assertRaisesRegex(Refused, "one rooted computation"):
            self.network.open(extraneous)

    def test_withholding_current_leaf_stops_before_any_sibling(self):
        checked = self.network.open(self.old)
        consulted = []
        def read(op, arg):
            consulted.append((op, arg))
            return None
        waiting = checked.repair(read)
        self.assertEqual(consulted, [("depot", 1)])
        self.assertEqual(waiting.pending, (("desk", 1), ("quote", 1), ("item", 1),
                                           ("shipment", 1), ("depot", 1)))
        self.assertEqual(self.network.open(waiting.archive()).pending, waiting.pending)
        bad = deepcopy(waiting.archive())
        bad["nodes"][-1]["value"] = [42, True]
        with self.assertRaisesRegex(Refused, "pending evidence"):
            self.network.open(bad)
