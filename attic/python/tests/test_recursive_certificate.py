"""Erasing a physical proof layout preserves every ordered source-level call."""
from copy import deepcopy
import unittest

from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime.environment_queries import LeafAnswer
from runtime.language import NativeKernel
from runtime.recursive_environment import RecursiveEnvironment
from runtime.vat import Refused


class PortableLayout(unittest.TestCase):
    def test_duplicate_premises_and_reordered_storage(self):
        n = ["Nat", "Nat"]
        body = call("reading", 1, "a", call("reading", 2, "b",
                    call("reading", 1, "again", {"return": var("b")})))
        env = RecursiveEnvironment(NativeKernel(native_worker()), {"leaves": {"reading": n},
            "programs": [["compute", {"inputs": {"x": "Nat"}, "result": "Nat", "operations": {"reading": n},
                                      "body": body}]]})
        actual = env.start("compute", 7, 1, lambda _, arg: LeafAnswer(99, (arg,)))
        encoded = actual.certificate()
        one, two, root = encoded["nodes"]
        self.assertEqual(root["calls"], [0, 1, 0])
        offered = dict(encoded, root=3, nodes=[two, one, deepcopy(one), dict(root, calls=[1, 0, 2])])
        opened = env.open_certificate(offered, max_stage=1)
        self.assertEqual(actual.root_citations, opened.root_citations)
        self.assertEqual(encoded, opened.certificate())

        reversed_calls = dict(offered, nodes=[*offered["nodes"][:-1], dict(root, calls=[0, 1, 2])])
        with self.assertRaisesRegex(Refused, "ordered source evaluation"):
            env.open_certificate(reversed_calls)
        conflict = deepcopy(offered)
        conflict["nodes"][2]["origin"] = [666]
        with self.assertRaisesRegex(Refused, "conflicting derivations"):
            env.open_certificate(conflict)
        unreferenced = dict(offered, nodes=[*offered["nodes"][:-1], dict(root, calls=[1, 0, 1])])
        with self.assertRaisesRegex(Refused, "one rooted computation"):
            env.open_certificate(unreferenced)
