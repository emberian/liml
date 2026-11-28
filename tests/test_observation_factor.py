"""Native owner-cut checks with the seal verifier stubbed at its publication boundary."""
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_family import policy, source
from runtime import scoped_observation, scoped_store
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused


ROOTS = {"direct": 401, "first": 402, "second": 403}
STANDING = [[401, 0, 1], [402, 0, 0]]
SECOND_EDGE = [403, 0, 1]


def leg(ticket, root, *, reverse=False, origin="shared-receipt"):
    # A publication as returned by the seal verifier. Equal readings at two
    # different positions keep all policy distinctions visible in the report.
    reader = {"return": 96}
    pairs = [[5, 96], [7, 96]]
    seal = {"world": ticket["world"], "branch": ticket["branch"], "root": root}
    item = {"issuer": seal["world"], "origin": origin, "source_ticket": ticket, "ticket": ticket,
            "source": 41, "label": 41, "fact": SECOND_EDGE, "before": reader, "after": reader,
            "old_pairs": pairs, "new_pairs": pairs}
    return {"seal": seal, "observation": item, "reverse": reverse}


class ObservationFactor(unittest.TestCase):
    def setUp(self):
        self.store = Store(":memory:", 6, NativeKernel(native_worker()))
        self.addCleanup(self.store.close)
        seal = patch.object(scoped_observation, "verify_publication", return_value="fixture-certificate")
        seal.start()
        self.addCleanup(seal.stop)

    def start(self, program):
        return self.store.turn({"op": "start-scoped", "branch": 1, "source": program,
                                "live_policy": policy(*STANDING), "replay_policy": policy()})

    def recut(self, ticket, facts):
        return self.store.turn({"op": "set-scoped-authority", "branch": 1, "ticket": ticket,
                                "live_policy": policy(*facts), "replay_policy": policy()})["ticket"]

    def compare(self, owner, first, second, **options):
        return self.store.turn({"op": "factor-scoped-observations", "first": first, "second": second,
                                "owner": {"branch": 1, "ticket": owner, "roots": ROOTS}, "origin": 0, **options})

    def test_consumer_evaluates_only_a_directly_authorized_endpoint(self):
        ticket = self.start(source())["ticket"]
        first, second = leg(ticket, 80, reverse=True), leg(ticket, 81)
        # A native read of missing journal evidence would fail at position 0.
        # Initially the direct relation admits only position 1.
        body = {"if": [{"eq": [{"param": "position"}, 1]}, {"return": {"param": "candidate"}},
                       {"return": {"evidence": [0, "answer"]}}]}
        result = self.compare(ticket, first, second, consumer=body)
        self.assertEqual(result["consumer"], {"program": body, "readings": [[1, 7]], "uniform": []})
        self.assertEqual(result["middle"][0]["readout_missing"], [{"reading": 7, "positions": [1]}])
        wider = self.recut(ticket, [*STANDING, [401, 0, 0]])
        with self.assertRaisesRegex(Refused, "missing evidence row"):
            self.compare(wider, first, second, consumer=body)
        with self.assertRaisesRegex(Refused, "word range"):
            self.compare(wider, first, second, consumer={"return": 2**64})
        empty = self.recut(wider, [])
        self.assertEqual(self.compare(empty, first, second, consumer=body)["consumer"]["readings"], [])
        with self.assertRaisesRegex(Refused, "wrong result type"):
            self.compare(empty, first, second, consumer={"return": True})

    def test_parked_payment_does_not_become_a_standing_gate(self):
        family = ["Family", "Nat", 0, [[41, True, *SECOND_EDGE]]]
        program = source()
        program["setup"][0]["source"]["declare"]["reply"] = family
        program["client"]["program"]["operations"]["survey"][1] = family
        head = self.start(program)
        for _ in range(4):
            head = self.store.turn({"op": "step-scoped", "branch": 1, "ticket": head["ticket"]})
        self.assertEqual(head["status"], "family-wait")
        self.assertEqual(head["event"]["missing"], [SECOND_EDGE])

        # Seed the post-deposit state at this real parked invocation. The
        # receipt and policy branches below both use native Ground checking.
        with self.store.transaction():
            state = self.store.state("1")
            state["ground_payments"] = [SECOND_EDGE]
            self.store.save("1", state)
            paid = scoped_store.ticket(self.store, "1", state)
        resumed = self.store.turn({"op": "reopen-scoped", "branch": 1, "residual": True})
        self.assertEqual(resumed["ticket"], paid)
        self.assertEqual(resumed["residual"], {"required": [SECOND_EDGE], "missing": []})
        first, second = leg(paid, 80, reverse=True), leg(paid, 81)
        denied = self.compare(paid, first, second)
        self.assertEqual(denied["direct"], [1])
        self.assertEqual(denied["middle"], [{"position": 0, "ends": [], "covered": [], "missing": [1]}])
        self.assertEqual((denied["uniform"], denied["unliftable"]), ([], [1]))

        funded = self.recut(paid, [*STANDING, SECOND_EDGE])
        granted = self.compare(funded, first, second)
        self.assertEqual(granted["direct"], [1])
        self.assertEqual(granted["middle"], [{"position": 0, "ends": [1], "covered": [1], "missing": []}])
        self.assertEqual((granted["uniform"], granted["unliftable"]), ([0], []))
        with self.assertRaisesRegex(Refused, "stale or foreign"):
            self.compare(paid, first, second)

    def test_equal_tables_require_the_same_cut_and_archived_middle_receipt(self):
        constant = {"setup": [], "client": {"at": [6, 0], "values": {}, "links": {}, "program": {
            "inputs": {}, "operations": {}, "result": "Nat", "body": {"return": 0}}}}
        old = self.start(constant)["ticket"]
        same_image = self.recut(old, [*STANDING, SECOND_EDGE])
        self.assertEqual(old["image"], same_image["image"])
        self.assertNotEqual(old["epoch"], same_image["epoch"])
        first, second = leg(old, 80, reverse=True), leg(same_image, 81)
        self.assertEqual(first["observation"]["old_pairs"], second["observation"]["old_pairs"])
        with self.assertRaisesRegex(Refused, "middle occurrence table and cut"):
            self.compare(same_image, first, second)
        with self.assertRaisesRegex(Refused, "different archived proof receipts"):
            self.compare(same_image, first, leg(old, 81, origin="another-receipt"))


if __name__ == "__main__":
    unittest.main()
