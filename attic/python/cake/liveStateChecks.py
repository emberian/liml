"""The worker's routing decisions on the wire and through a graph. Run python3 -m unittest cake.liveStateChecks."""
import itertools
import os
from pathlib import Path
import signal
import tempfile
import unittest

from cake.liveStateBackend import LiveState
from runtime.interaction_net import InteractionNet


class LiveStateWire(unittest.TestCase):
    def setUp(self):
        self.state = self.enterContext(LiveState())

    def test_only_the_bound_route_under_both_grants_and_a_newer_cursor_is_accepted(self):
        provider, sink, slot, birth = 3, 4, 5, 6
        big = 2 ** 100
        for key, (last, lawful) in enumerate(itertools.product((None, 0, 1, big), (True, False))):
            sink = 10 + key
            self.assertEqual(self.state.bind(sink, slot, birth, provider), 1)
            epoch = self.state.bind(sink, slot, birth, provider)
            self.assertEqual(epoch, 2)
            if last is not None:
                self.assertEqual(self.state.mail(provider, sink, slot, epoch, birth, last, True, False, [7]), 2)
            self.state.law(provider, lawful)
            for moved, permit, n in itertools.product(range(6), (True, False), (0, 1, 2, big, big + 1)):
                route = [provider, sink, slot, epoch, birth]
                if moved < 5:
                    route[moved] += 1 if moved != 3 else -1
                accepted = moved == 5 and permit and lawful and (last is None or n > last)
                before = self.state.read(sink, slot)
                for value, changed in (([7], last is None), ([8], True), (None, last is not None)):
                    want = 0 if not accepted else 2 if changed else 1
                    case = (last, lawful, moved, permit, n, value)
                    self.assertEqual(self.state.plan(*route, n, permit, False, value), want, case)
                    self.assertEqual(self.state.plan(*route, n, permit, True, value), 2 if accepted else 0, case)
                self.assertEqual(self.state.read(sink, slot), before)
                self.assertEqual(self.state.read(route[1], route[2] if moved == 2 else slot)[0],
                                 0 if moved in (1, 2) else epoch)
            self.state.law(provider, True)

    def test_state_is_kept_between_calls(self):
        self.assertEqual(self.state.read(1, 2), (0, 0, None, None, None))
        self.assertEqual(self.state.bind(1, 2, 9, 5), 1)
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 4, True, False, [104, 105]), 2)
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 6, True, False, [104, 105]), 1)
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 6, True, True, [104, 105]), 0)
        self.assertEqual(self.state.read(1, 2), (1, 9, 5, 6, [104, 105]))
        self.assertEqual(self.state.law(5, False), (1, False))
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 7, True, True, [1]), 0)
        self.assertEqual(self.state.law(5, True), (2, True))
        self.assertEqual(self.state.law_read(5), (2, True))
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 7, True, True, []), 2)
        self.assertEqual(self.state.bind(1, 2, 9, None), 2)
        self.assertEqual(self.state.read(1, 2), (2, 9, None, None, None))
        self.assertEqual(self.state.mail(5, 1, 2, 1, 9, 8, True, True, [1]), 0)
        image = self.state.dump()
        with LiveState() as fresh:
            self.assertEqual(fresh.load(image), 0)
            self.assertEqual(fresh.read(1, 2), (2, 9, None, None, None))
            self.assertEqual(fresh.law_read(5), (2, True))
            self.assertEqual(fresh.dump(), image)
            # A worker that already has this slot and this law refuses both saved items.
            self.assertEqual(fresh.load(image), 2)
            self.assertEqual(fresh.dump(), image)
        with self.assertRaises(RuntimeError):
            self.state._ask([2, 1], lambda reply: True)

    def test_a_revocation_survives_snapshot_resume_and_fork(self):
        state = self.state
        self.assertEqual(state.bind(1, 2, 9, 5), 1)
        self.assertEqual(state.claim(30, 6, [1]), True)
        self.assertEqual(state.advance(30, 6, 0, [2]), 1)
        self.assertEqual(state.law_read(5), (0, True))  # a token captured now cites law epoch 0
        self.assertEqual(state.law(5, False), (1, False))
        image = state.dump()
        for _ in ("resume", "fork"):
            with LiveState() as fresh:
                self.assertEqual(fresh.load(image), 0)
                self.assertEqual(fresh.mail(5, 1, 2, 1, 9, 4, True, True, [1]), 0)
                self.assertIsNone(fresh.advance(30, 6, 0, [3]))  # the spent custody epoch stays spent
                self.assertEqual(fresh.law(5, True), (2, True))
                self.assertEqual(fresh.regraft(5, 3, 4, 7, 0, 0, True, [8]), (2, 0))
                self.assertEqual(fresh.mail(5, 1, 2, 1, 9, 4, True, True, [1]), 2)

    def test_a_killed_worker_is_rebuilt_from_its_journal(self):
        with tempfile.TemporaryDirectory() as scratch:
            journal = Path(scratch) / "worker.journal"
            first = LiveState(journal=journal)
            self.assertEqual(first.bind(1, 2, 9, 5), 1)
            self.assertEqual(first.law(5, True), (1, True))
            self.assertEqual(first.regraft(5, 3, 4, 7, 1, 0, True, list(range(200))), (0, 1))
            self.assertEqual(first.law(5, False), (2, False))
            self.assertEqual(first.claim(30, 6, [1]), True)
            self.assertEqual(first.advance(30, 6, 0, [2]), 1)
            image = first.dump()
            os.kill(first.process_id(), signal.SIGKILL)
            with self.assertRaises((RuntimeError, BrokenPipeError)):
                first.law_read(5)
            first.close()
            with LiveState(journal=journal) as second:
                self.assertEqual(second.dump(), image)
                self.assertEqual(second.mail(5, 1, 2, 1, 9, 4, True, True, [1]), 0)
                self.assertEqual(second.object_read(7), (1, list(range(200))))
                self.assertIsNone(second.advance(30, 6, 0, [3]))
                self.assertEqual(second.law(5, True), (3, True))
                self.assertEqual(second.regraft(5, 3, 4, 7, 1, 1, True, [8]), (2, 1))
                final = second.dump()
            with LiveState(journal=journal) as control:
                self.assertEqual(control.dump(), final)
            # Tooth: the second record is the bind request. With its first digit changed
            # the rebuilt worker never bound the slot.
            data = bytearray(journal.read_bytes())
            self.assertEqual(bytes(data[64 + 5:64 + 7]), b"1 ")
            data[64 + 5] ^= 1
            journal.write_bytes(data)
            with LiveState(journal=journal) as third:
                self.assertEqual(third.read(1, 2)[0], 0)
                self.assertNotEqual(third.dump(), final)

    def test_a_token_captured_before_a_revocation_is_refused_after_the_regrant(self):
        grant, world, authority, key = 5, 1, 2, 3
        self.assertEqual(self.state.law_read(grant), (0, True))
        # A name that was never granted may not write, whatever its token says.
        self.assertEqual(self.state.regraft(grant, world, authority, key, 0, 0, True, [8, 9]), (2, 0))
        self.assertEqual(self.state.law(grant, True), (1, True))
        token = (grant, world, authority, key, 1)
        self.assertEqual(self.state.regraft(*token, 1, True, [8, 9]), (3, 0))
        self.assertEqual(self.state.regraft(*token, 0, False, [8, 9]), (4, 0))
        self.assertEqual(self.state.regraft(grant, world + 1, authority, key, 1, 0, False, [8]), (4, 0))
        self.assertEqual(self.state.object_read(key), (0, []))
        self.assertEqual(self.state.regraft(*token, 0, True, [8, 9]), (0, 1))
        self.assertEqual(self.state.regraft(*token, 0, True, [7]), (3, 1))
        self.assertEqual(self.state.object_read(key), (1, [8, 9]))
        self.assertEqual(self.state.law(grant, False), (2, False))
        self.assertEqual(self.state.regraft(*token, 1, True, [7]), (2, 1))
        self.assertEqual(self.state.regraft(grant, world, authority, key, 2, 1, True, [7]), (2, 1))
        self.assertEqual(self.state.law(grant, True), (3, True))
        for _ in range(2):
            self.assertEqual(self.state.regraft(*token, 1, True, [7]), (2, 1))
        self.assertEqual(self.state.regraft(grant, world, authority, key, 2, 1, True, [7]), (2, 1))
        self.assertEqual(self.state.object_read(key), (1, [8, 9]))
        self.assertEqual(self.state.regraft(grant, world, authority, key, 3, 1, True, []), (0, 2))
        self.assertEqual(self.state.object_read(key), (2, []))
        self.assertEqual(self.state.object_read(key + 1), (0, []))

    def test_an_accepted_custody_turn_spends_its_epoch(self):
        endpoint = 4
        self.assertIsNone(self.state.owner_read(endpoint))
        self.assertIsNone(self.state.advance(endpoint, 7, 0, [2]))
        self.assertTrue(self.state.claim(endpoint, 7, [1]))
        self.assertFalse(self.state.claim(endpoint, 8, [1]))
        self.assertEqual(self.state.owner_read(endpoint), (7, 0, [1]))
        self.assertIsNone(self.state.advance(endpoint, 8, 0, [2]))
        self.assertIsNone(self.state.advance(endpoint, 7, 1, [2]))
        self.assertEqual(self.state.advance(endpoint, 7, 0, [2]), 1)
        self.assertIsNone(self.state.advance(endpoint, 7, 0, [3]))
        self.assertIsNone(self.state.delegate(endpoint, 7, 0, 9))
        self.assertEqual(self.state.owner_read(endpoint), (7, 1, [2]))
        self.assertEqual(self.state.delegate(endpoint, 7, 1, 9), 2)
        self.assertEqual(self.state.owner_read(endpoint), (9, 2, [2]))
        for epoch in (0, 1, 2):
            self.assertIsNone(self.state.advance(endpoint, 7, epoch, [3]))
        self.assertIsNone(self.state.delegate(endpoint, 9, 1, 7))
        self.assertEqual(self.state.advance(endpoint, 9, 2, []), 3)
        # The empty session is closed. Its owner cannot reopen it.
        self.assertIsNone(self.state.advance(endpoint, 9, 3, [1]))
        self.assertIsNone(self.state.delegate(endpoint, 9, 3, 7))
        self.assertEqual(self.state.owner_read(endpoint), (9, 3, []))
        self.assertEqual(self.state.exchange([10, endpoint, 9, 3, 0]), [2])
        self.assertEqual(self.state.exchange([10, endpoint, 9, 3, 2, 1]), [2])


class CheckedRouteTests(unittest.TestCase):
    def test_turn_produces_only_the_live_view_patch(self):
        net = self.enterContext(InteractionNet(lambda _: True))
        net.source("first", "text")
        net.source("second", "text")
        net.node("ui", "view")
        old = net.connect("first", "ui")
        net.reply(old, 100, "queued under first provider")
        new = net.connect("second", "ui")
        net.reply(new, 0, "second provider")
        net.reply(new, 0, "replay")
        net.reply(new, 1, "second provider")
        self.assertEqual(net.advance(), [{"view": "ui", "value": "second provider"}])
        self.assertEqual(net.reading("ui"), (1, "second provider"))
        net.reply(new, 2, None)
        net.reply(new, 1, "arrived late")
        self.assertEqual(net.advance(), [{"view": "ui", "value": None}])
        self.assertEqual(net.reading("ui"), (2, None))

    def test_snapshot_rechecks_destination_grant_and_preserves_next_batch(self):
        net = self.enterContext(InteractionNet(lambda _: True))
        net.source("s", "text")
        net.node("cache", "hold")
        net.node("ui", "view")
        net.connect("s", "cache")
        net.connect("cache", "ui")
        net.publish("s", "saved")
        self.assertEqual(net.advance(), [])
        self.assertEqual(net.pending(), 1)
        image = net.snapshot()
        refused = self.enterContext(InteractionNet.resume(image, lambda _: False))
        self.assertEqual(refused.advance(), [])
        self.assertIsNone(refused.value("ui"))
        revoked = self.enterContext(InteractionNet.resume(image, lambda _: True))
        revoked.revoke("cache")
        self.assertEqual(revoked.advance(), [])
        self.assertIsNone(revoked.value("ui"))
        allowed = self.enterContext(InteractionNet.resume(image, lambda _: True))
        self.assertEqual(allowed.snapshot(), image)
        self.assertEqual(allowed.advance(), [{"view": "ui", "value": "saved"}])

    def test_a_revoked_provider_is_silent_until_granted_again(self):
        net = self.enterContext(InteractionNet(lambda _: True))
        net.source("s", "text")
        net.node("ui", "view")
        route = net.connect("s", "ui")
        net.revoke("s")
        net.reply(route, 1, "while revoked")
        self.assertEqual(net.advance(), [])
        self.assertEqual(net.reading("ui"), (None, None))
        net.grant("s")
        net.reply(route, 1, "after the grant")
        self.assertEqual(net.advance(), [{"view": "ui", "value": "after the grant"}])

    def test_sibling_origins_and_repeated_events(self):
        net = self.enterContext(InteractionNet(lambda _: True))
        net.source("click", "text", mode="event")
        net.node("counter", "count", kind="text")
        net.connect("click", "counter")
        left = self.enterContext(net.fork("left", lambda _: True))
        right = self.enterContext(net.fork("right", lambda _: True))
        live = left.connect("click", "counter")
        stale = right.connect("click", "counter")
        self.assertEqual(live.epoch, stale.epoch)
        for r, cursor in ((live, 1), (stale, 100), (live, 2), (live, 2)):
            left.reply(r, cursor, "same click")
        left.advance()
        self.assertEqual(left.value("counter"), 2)
        self.assertEqual(left.cursor("counter"), 2)


if __name__ == "__main__":
    unittest.main()
