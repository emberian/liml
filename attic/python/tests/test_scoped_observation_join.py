"""A joint reader correlates coordinates at the exact same alternative occurrence."""
from copy import deepcopy
import unittest

from cake.replay import native_worker
from runtime import scoped_observation, scoped_observation_join as join
from runtime.capsule_store import digest
from runtime.language import NativeKernel
from runtime.resident import Store


def column(root, old, new):
    ticket = {"format": "scoped-ticket/1", "world": 12, "branch": 1, "revision": 3, "epoch": 5,
              "image": "1" * 64, "authority": "2" * 64, "origin": None}
    return {"kind": "scoped-observation", "issuer": {"world": 12, "root": root},
            "source_ticket": dict(ticket, world=6, epoch=1), "ticket": ticket,
            "source": 19, "label": 23, "origin": "3" * 64, "fact": [5, 7, 88],
            "rule": {"ground": [5, 7], "provider": {"world": 2, "root": 3}, "cases": [[23, [88, 88]]]},
            "claim": {"scope": [54, 1, 12], "cases": [[23, [88, 88]]]},
            "before": {"return": {"param": "position"}}, "after": {"return": root},
            "old_pairs": old, "new_pairs": new,
            "registration": digest(["registration", root]), "certificate": {"event_sha256": digest(["event", root])}}


class JoinedObservation(unittest.TestCase):
    def test_equal_scalar_images_can_have_disjoint_joint_images(self):
        diagonal = column(81, [[7, 0], [7, 1]], [[88, 0], [88, 1]])
        crossed = column(82, [[7, 0], [7, 1]], [[88, 1], [88, 0]])
        old, new = join.joined_graphs([diagonal, crossed])
        self.assertEqual(old, [[7, [0, 0]], [7, [1, 1]]])
        self.assertEqual(new, [[88, [0, 1]], [88, [1, 0]]])
        for i in range(2):
            self.assertCountEqual([v[i] for _, v in old], [v[i] for _, v in new])
        self.assertTrue({tuple(v) for _, v in old}.isdisjoint(tuple(v) for _, v in new))
        self.assertEqual(join.joined_graphs([crossed, diagonal])[1], [[88, [1, 0]], [88, [0, 1]]])

    def test_same_values_cannot_join_across_a_different_cut_receipt_claim_or_case(self):
        item = column(81, [[7, 0]], [[88, 1]])
        changed = {"source_ticket": dict(item["source_ticket"], epoch=2),
                   "ticket": dict(item["ticket"], authority="4" * 64), "source": 20, "label": 24,
                   "origin": "5" * 64, "fact": [5, 7, 89],
                   "rule": dict(item["rule"], provider={"world": 2, "root": 4}),
                   "claim": dict(item["claim"], scope=[54, 1, 13])}
        for field, mutation in changed.items():
            with self.subTest(field=field), self.assertRaises(ValueError):
                join.joined_graphs([item, dict(item, **{field: mutation})])
        python_equal = dict(item["ticket"], branch=True)
        self.assertEqual(python_equal, item["ticket"])
        with self.assertRaises(ValueError):
            join.joined_graphs([item, dict(item, ticket=python_equal)])

    def test_both_sides_validate_ordinal_alignment_even_for_the_same_multiset(self):
        pairs = [[7, 100], [8, 110], [8, 110]]
        left = column(81, pairs, pairs)
        for side in ("old_pairs", "new_pairs"):
            for other in (pairs[:2], [pairs[1], pairs[0], pairs[2]]):
                with self.subTest(side=side, other=other), self.assertRaises(ValueError):
                    join.joined_graphs([left, dict(left, **{side: other})])
        both = [[7, [100, 100]], [8, [110, 110]], [8, [110, 110]]]
        self.assertEqual(join.joined_graphs([left, left]), (both, both))

    def test_empty_fibers_keep_arity_and_only_bounded_naturals_are_class_coordinates(self):
        empty = column(81, [], [])
        self.assertEqual(join.joined_graphs([empty] * join.MAX_ARITY), ([], []))
        for invalid in ([], [empty] * (join.MAX_ARITY + 1)):
            with self.subTest(width=len(invalid)), self.assertRaises(ValueError):
                join.joined_graphs(invalid)
        top = (1 << 64) - 1
        half = column(82, [], [[top, top]])
        self.assertEqual(join.joined_graphs([half]), ([], [[top, [top]]]))
        for side in ("old_pairs", "new_pairs"):
            for bad in ([True, 1], [1, False], [0, -1], [1 << 64, 0], [0, 1 << 64], [0, 1, 2]):
                with self.subTest(side=side, row=bad), self.assertRaises(ValueError):
                    join.joined_graphs([dict(empty, **{side: [bad]})])

    def test_foreign_parent_commitment_must_be_imported_at_its_actual_seal(self):
        kernel = NativeKernel(native_worker())
        issuer, receiver = Store(":memory:", 12, kernel), Store(":memory:", 7, kernel)
        self.addCleanup(issuer.close)
        self.addCleanup(receiver.close)
        policy = {"default": True, "exceptions": []}
        source = {"setup": [], "client": {"at": [6, 0], "values": {}, "links": {}, "program": {
            "inputs": {}, "operations": {}, "result": "Nat", "body": {"return": 0}}}}
        start = {"op": "start-scoped", "branch": 1, "source": source, "live_policy": policy, "replay_policy": policy}
        ticket = issuer.turn(start)["ticket"]
        parent = dict(column(81, [], []), ticket=ticket)
        seal_cmd = {"op": "seal-scoped", "branch": 1, "root": 70}
        early = issuer.turn(seal_cmd)
        # Only the parent commitment is needed to exercise the anchor boundary.
        # Scalar-reader replay and Candle verification run in the integration test.
        with issuer.transaction():
            issuer.db.execute("INSERT INTO scoped_observation_roots VALUES (?,?,?,?)",
                              ("1", digest(ticket), "81", digest(parent)))
        issued = issuer.turn(dict(seal_cmd, root=71))

        def address(archive):
            return {k: archive[k] for k in ("world", "branch", "root")}

        receiver.turn(start)
        receiver.turn(dict(seal_cmd, root=71))  # same root under a different world
        with self.assertRaises(ValueError):
            scoped_observation.open_seal(receiver, address(issued))
        for child, archive in ((4, early), (5, issued)):
            receiver.turn({"op": "install-scoped", "branch": child, "archive": archive,
                           "live_policy": policy, "replay_policy": policy})
        with self.assertRaises(ValueError):
            scoped_observation.require_anchor(parent, scoped_observation.open_seal(receiver, address(early)))
        opened = scoped_observation.open_seal(receiver, address(issued))
        scoped_observation.require_anchor(parent, opened)
        altered = deepcopy(parent)
        altered["after"] = {"return": 42}
        with self.assertRaises(ValueError):
            scoped_observation.require_anchor(altered, opened)
        with self.assertRaises(ValueError):
            scoped_observation.open_seal(receiver, dict(address(issued), branch=2))

        # The outer commitment can be opened even when only one of its two
        # parent seals is installed. Full verification must still request both.
        second_seal = issuer.turn(dict(seal_cmd, root=72))
        parents = [{"publication": parent, "seal": address(seal)} for seal in (issued, second_seal)]
        registration = {"op": "publish-scoped-observation-join", "root": 82, "branch": 1,
                        "ticket": ticket, "parents": parents}
        product = {"kind": "scoped-observation-join", "issuer": {"world": 12, "root": 82}, "ticket": ticket,
                   "parents": parents, "arity": 2, "old_pairs": [], "new_pairs": [], "registration": digest(registration),
                   "certificate": {"event_sha256": digest("unverified")}}
        with issuer.transaction():
            issuer.db.execute("INSERT INTO scoped_observation_roots VALUES (?,?,?,?)",
                              ("1", digest(ticket), "82", digest(product)))
        joint_seal = issuer.turn(dict(seal_cmd, root=73))
        receiver.turn({"op": "install-scoped", "branch": 6, "archive": joint_seal,
                       "live_policy": policy, "replay_policy": policy})
        with self.assertRaisesRegex(ValueError, "independently imported scoped seal"):
            receiver.turn({"op": "verify-scoped-observation-join", "observation": product, "seal": address(joint_seal)})
