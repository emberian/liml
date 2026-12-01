"""A newborn can enter a suspended observer. It cannot become an old event's cause."""

from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.history_extension import check_extension, is_descendant, prior_ranks
from runtime.mesh import Mesh, local_member


def event(number, time):
    return {"id": number, "time": time, "site": 2, "group": 7,
            "demand": [20, 42, 4, number, 1]}


class HistoryExtensionTests(unittest.TestCase):
    def test_immutable_payload_and_incoming_edges(self):
        old = [event(10, 1), event(30, 3)]
        edges = [[10, 30]]
        born = [*old, event(20, 2)]
        check_extension(old, edges, born, [*edges, [10, 20]])
        revised = deepcopy(born)
        revised[0]["demand"][1] += 1
        for events, causes in [(born[1:], edges), (revised, edges), (born, []),
                               (born, [*edges, [20, 30]]), (born + [born[-1]], edges)]:
            with self.subTest(events=events, causes=causes), self.assertRaises(ValueError):
                check_extension(old, edges, events, causes)
        self.assertEqual(prior_ranks(born, [[10, 4], [30, 6]]), {10: 4, 30: 6, 20: 2})

    def test_descendant_may_skip_generations_but_cannot_jump_to_sibling(self):
        parents = {10: None, 11: 10, 12: 11, 13: 10}
        self.assertTrue(is_descendant(10, 12, parents.__getitem__))
        self.assertTrue(is_descendant(12, 12, parents.__getitem__))
        self.assertFalse(is_descendant(11, 13, parents.__getitem__))
        self.assertFalse(is_descendant(11, 10, parents.__getitem__))
        self.assertFalse(is_descendant(10, 21, {20: 21, 21: 20}.__getitem__))

    def test_born_while_parked_and_atomically_advance_to_descendant(self):
        world, branch, key = 10, 1, 50
        old = [event(10, 1), event(30, 3)]
        born = [*old, event(20, 2)]
        edges = [[10, 30]]
        with tempfile.TemporaryDirectory() as path, Mesh({
            world: local_member(world, Path(path) / "owner.db")
        }) as mesh:
            def invoke(op, **fields):
                return mesh.invoke(world, {"op": op, **fields})

            def change(actor, history, level, rank):
                change = {"target": branch, "history": history, "level": level,
                          "rank": rank, "cite": []}
                invoke("start", branch=actor, program=[{"refoliate": change}])
                return invoke("tick", branch=actor)

            invoke("publish-history", root=10, events=old, edges=edges)
            invoke("grant", branch=branch, key=key)
            stage = {"history": 10, "level": 1, "group": 7, "quantifier": "all",
                     "key": key, "value": 9, "cite": []}
            invoke("start", branch=branch, program=[{"stage": stage}, {"regraft": {}}])
            invoke("tick", branch=branch)
            parked = invoke("tick", branch=branch)
            self.assertIn(old[0]["demand"], parked["missing"])
            for actor in (2, 3, 4):
                invoke("allow-observer", branch=branch, editor=actor)
            previous = {"event": "previous"}
            change(2, 10, 4, {"add": [previous, 3]})
            before = invoke("inspect", branch=branch)
            archived = invoke("root-info", root=10)

            # New root committed after stage and after the observer's first clock.
            invoke("publish-history", root=11, parent=10, events=born, edges=edges)
            self.assertEqual(invoke("inspect", branch=branch), before)
            with self.assertRaises(ValueError):
                invoke("publish-history", root=12, parent=10, events=born, edges=[*edges, [20, 30]])
            self.assertIsNone(invoke("root-info", root=12))
            invoke("publish-history", root=13, events=born, edges=edges)
            with self.assertRaises(ValueError):
                change(3, 13, 2, previous)
            self.assertEqual(invoke("inspect", branch=branch), before)

            # Previous dispositions were 4 and 6. Only the newborn starts at 2.
            change(4, 11, 2, previous)
            after = invoke("inspect", branch=branch)
            self.assertEqual(after["proposal"]["historical"], before["proposal"]["historical"])
            self.assertEqual(invoke("tick", branch=branch)["missing"], [born[-1]["demand"]])
            self.assertEqual(invoke("root-info", root=10), archived)
            self.assertIsNone(invoke("target", key=key))


if __name__ == "__main__":
    unittest.main()
