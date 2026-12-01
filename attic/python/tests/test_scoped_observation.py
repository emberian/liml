"""Native reads of case occurrences and the scoped seal that commits their publication."""
import unittest

from cake.replay import native_worker
from runtime import scoped_observation
from runtime.capsule_store import digest
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


OPEN = {"default": True, "exceptions": []}


def journal_turn(value):
    return {"event": {"journal": [[1, 2, 3, 4, 5, 6, 7, value]]}}


class ScopedObservation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())

    def test_each_duplicate_has_its_own_position_and_reads_its_own_cut(self):
        image = {"turns": [journal_turn(11), journal_turn(29)]}
        before = {"world": 6, "branch": 1, "revision": 1, "epoch": 3}
        after = {"world": 8, "branch": 2, "revision": 2, "epoch": 7}
        expr = {"add": [{"param": "position"}, {"evidence": [0, "answer"]}]}
        for field in ("candidate", "label", "world", "branch", "revision", "epoch"):
            expr = {"add": [expr, {"param": field}]}
        body = {"return": expr}
        record = {"ticket": before, "claim": {"cases": [[19, [4, 4, 5]]]}}
        item = {"source": 19, "label": 23, "before": body, "after": body,
                "ticket": after, "claim": {"cases": [[23, [4, 6, 4]]]}}
        old, new = scoped_observation._graphs(self.kernel, item, record, image)
        self.assertEqual(old, [[4, 45], [4, 46], [5, 48]])
        self.assertEqual(new, [[4, 75], [6, 78], [4, 77]])

    def test_empty_fiber_still_typechecks_the_authored_reader_and_absent_evidence_fails(self):
        ticket = {"world": 6, "branch": 1, "revision": 1, "epoch": 0}
        image = {"turns": [journal_turn(0)]}

        def read(options, body):
            return scoped_observation._read(self.kernel, body, 3, {"cases": [[3, options]]}, ticket, image)

        self.assertEqual(read([], {"return": 0}), [])
        with self.assertRaisesRegex(Refused, "wrong result type"):
            read([], {"return": True})
        with self.assertRaisesRegex(Refused, "unbound"):
            read([], {"return": {"param": "invented"}})
        with self.assertRaisesRegex(Refused, "missing evidence row"):
            read([0], {"return": {"evidence": [1, "answer"]}})

    def test_seal_indexes_only_its_ticket_and_earlier_seals_stay_immutable(self):
        source = {"setup": [], "client": {"at": [6, 0], "values": {}, "links": {}, "program": {
            "inputs": {}, "operations": {}, "result": "Nat", "body": {"return": 0}}}}
        issuer = Store(":memory:", 6, self.kernel)
        self.addCleanup(issuer.close)
        started = {"op": "start-scoped", "source": source, "live_policy": OPEN, "replay_policy": OPEN}
        first = issuer.turn(dict(started, branch=1))["ticket"]
        sibling = issuer.turn(dict(started, branch=2))["ticket"]

        def seal(branch, root):
            return issuer.turn({"op": "seal-scoped", "branch": branch, "root": root})

        before = seal(1, 70)
        self.assertNotIn("observations", before)
        # Seed the publisher's index directly. This isolates the durable seal
        # operation from the separately exercised Candle publication procedure.
        def index(ticket, root):
            publication = digest([ticket, root])
            with issuer.transaction():
                issuer.db.execute("INSERT INTO scoped_observation_roots VALUES (?,?,?,?)",
                                  (str(ticket["branch"]), digest(ticket), str(root), publication))
            return [root, publication]

        local, other = index(first, 80), index(sibling, 81)
        self.assertEqual(seal(1, 70), before)
        published = seal(1, 71)
        self.assertEqual(published["observations"], [local])
        self.assertEqual(seal(2, 72)["observations"], [other])
        later = issuer.turn({"op": "set-scoped-authority", "branch": 1, "ticket": first,
                             "replay_policy": OPEN, "live_policy": {"default": False, "exceptions": []}})["ticket"]
        self.assertEqual(later["image"], first["image"])
        self.assertNotEqual(later["epoch"], first["epoch"])
        self.assertNotIn("observations", seal(1, 73))
        self.assertEqual(seal(1, 71), published)

        receiver = Store(":memory:", 7, self.kernel)
        self.addCleanup(receiver.close)
        install = {"op": "install-scoped", "branch": 4, "archive": published,
                   "live_policy": OPEN, "replay_policy": OPEN}
        for refs in ([local, local], [[published["root"], local[1]]]):
            with self.subTest(refs=refs), self.assertRaisesRegex(Refused, "conflicting immutable observation root"):
                receiver.turn(dict(install, archive=dict(published, observations=refs)))
        arrived = receiver.turn(install)
        self.assertEqual(arrived["ticket"]["origin"], {"world": 6, "branch": 1, "root": 71})
        with self.assertRaisesRegex(Refused, "different publication"):
            receiver.turn(dict(install, branch=5, archive=dict(published, observations=[other])))
