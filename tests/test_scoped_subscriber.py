"""Run an authored attention policy on an actual parked dependent operation."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock

from examples.scoped_family import FAMILY, policy, set_cut, step, survey_return
from runtime import scoped_interaction_protocol as wire
from runtime.interaction_net import InteractionNet
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.scoped_interaction_observer import ScopedSubscriber, control_policy, rank_actions, request_policy
from runtime.vat import Refused


class ScopedSubscriberTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Sites 41 and 70 both admit the same fact. Asking either of them
        # repairs both. Another distinct ground ties for the best priority.
        edition = ["Family", "Nat", 1, [
            *FAMILY[3], [52, True, 32, 8, 89], [70, *FAMILY[3][0][1:]], [80, True, 33, 8, 90]]]
        with TemporaryDirectory() as folder, Mesh({71: local_member(71, Path(folder) / "owner.db")}) as mesh:
            old = survey_return(mesh, 71, 1, 0, policy())
            parked = step(mesh, 71, 1, old, edition=edition)
            assert parked["status"] == "family-wait"
            head = mesh.invoke(71, {"op": "reopen-scoped", "branch": 1, "residual": True})
            cls.offer = wire.capture(head, ())
            catalog = [(41, ["Family", "Nat", 2, edition[3]]),
                       (99, ["Family", "Nat", 3, [*edition[3], [90, False, 45, 46, 47]]])]
            cls.open_menu = wire.capture(head, catalog)
            set_cut(mesh, 71, 1, parked, policy(), policy(*map(list, cls.offer.missing)))
            paid = mesh.invoke(71, {"op":"reopen-scoped", "branch": 1, "residual": True})
            cls.paid_menu = wire.capture(paid, catalog)

    def test_ranked_emissions_use_admitted_offer_and_survive_graph_save(self):
        net, kernel = InteractionNet(lambda _: True), Mock(wraps=NativeKernel())
        net.source("view", "words")
        # The real row[0] contains result 88. Prefer the later of two
        # equivalent case sites for their shared missing fact.
        program = request_policy({"eq": [{"evidence": [0, "answer"]}, {"param": "result"}]},
                                 priority={"if": [{"eq": [{"param": "site"}, 41]}, 1, 0]})
        receiver = ScopedSubscriber.attach(net, "traffic", "view", program)
        net.node("edits", "react", kind="words")
        net.connect(receiver.output, "edits")
        net.publish("view", self.offer.words())
        self.assertIsNone(receiver.react(kernel))
        net.advance()
        self.assertEqual(receiver.react(kernel), wire.RequestSite(52))
        self.assertEqual(kernel.evaluate.call_count, 8)
        self.assertIsNone(receiver.react(kernel))
        net.advance()
        self.assertEqual(wire.resolve(self.offer, net.value("edits")), wire.RequestSite(52))

        image = receiver.snapshot()
        net = InteractionNet.resume(net.snapshot(), lambda _: True)
        receiver = ScopedSubscriber.restore(net, image)
        net.publish("view", None)
        net.advance()
        self.assertIsNone(receiver.react(kernel))
        net.publish("view", self.offer.words())
        net.advance()
        self.assertIsNone(receiver.react(kernel))
        self.assertEqual(receiver.react(kernel, next_site=True), wire.RequestSite(70))
        self.assertEqual(receiver.react(kernel, next_site=True), wire.RequestSite(80))
        self.assertIsNone(receiver.react(kernel, next_site=True))
        self.assertEqual(kernel.evaluate.call_count, 16)
        events = []
        net.advance(delivered=events)
        self.assertEqual([wire.resolve(self.offer, e.value) for e in events],
                         [wire.RequestSite(70), wire.RequestSite(80)])

    def test_declining_and_replacing_the_subscription(self):
        net = InteractionNet(lambda _: True)
        net.source("view", "words")
        sub = ScopedSubscriber.attach(net, "decline", "view", request_policy(False))
        net.publish("view", self.offer.words())
        net.advance()
        self.assertIsNone(sub.react(NativeKernel()))
        self.assertIsNone(sub.react(NativeKernel(), next_site=True))
        saved = sub.snapshot()
        net.connect("view", "decline/offer")
        with self.assertRaisesRegex(Refused, "another binding"):
            ScopedSubscriber.restore(net, saved)
        with self.assertRaisesRegex(Refused, "changed"):
            sub.react(NativeKernel())

    def test_control_menu_is_cut_relative_and_keeps_action_names_disjoint(self):
        kernel = NativeKernel()
        ranked = control_policy(True)
        # Numeric name 41 designates both an old case and a distinct catalog entry.
        self.assertEqual(rank_actions(kernel, ranked, self.open_menu),
                         (wire.RequestSite(41), wire.RequestSite(52), wire.RequestSite(80),
                          wire.AdoptEdition(41), wire.AdoptEdition(99)))
        self.assertEqual(rank_actions(kernel, ranked, self.paid_menu),
                         (wire.AdoptEdition(41), wire.AdoptEdition(99), wire.Resume()))
        target_changed = {"eq": [{"param": "target_count"}, {"add": [{"param": "case_count"}, 1]}]}
        net = InteractionNet(lambda _: True)
        net.source("offer", "words")
        subscriber = ScopedSubscriber.attach(net, "control", "offer", control_policy(
            {"if": [target_changed, True, {"eq": [{"param": "kind"}, 2]}]},
            priority={"if": [{"eq": [{"param": "kind"}, 2]}, 0, 1]}))
        net.node("edits", "react", kind="words")
        net.connect(subscriber.output, "edits")
        net.publish("offer", self.open_menu.words())
        net.advance()
        self.assertEqual(subscriber.react(kernel), wire.AdoptEdition(99))
        net.advance()
        self.assertEqual(wire.resolve(self.open_menu, net.value("edits")), wire.AdoptEdition(99))
        net.publish("offer", self.paid_menu.words())
        net.advance()
        self.assertEqual(subscriber.react(kernel), wire.Resume())
        net.advance()
        archive = subscriber.snapshot()
        self.assertEqual(archive["format"], "scoped-subscriber/2")
        net = InteractionNet.resume(net.snapshot(), lambda _: True)
        subscriber = ScopedSubscriber.restore(net, archive)
        self.assertIsNone(subscriber.react(kernel))
        self.assertEqual(subscriber.react(kernel, next_action=True), wire.AdoptEdition(99))
        self.assertIsNone(subscriber.react(kernel, next_action=True))
        with self.assertRaisesRegex(Refused, "interface"):
            ScopedSubscriber.restore(net, dict(archive, format="scoped-subscriber/1"))


if __name__ == "__main__":
    unittest.main()
