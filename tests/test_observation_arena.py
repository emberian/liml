"""Check the owner-ticket race at publication and at a reached resident read."""
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.committed_survey import source as consumer
from examples.scoped_family import policy, source as survey
from runtime import chart_game, environment_store, json_words, observation_factor
from runtime.language import NativeKernel
from runtime.resident import Store
from runtime.vat import Refused
from tests.test_observation_factor import ROOTS, STANDING, leg


class GameCut(unittest.TestCase):
    def setUp(self):
        self.store = Store(":memory:", 6, NativeKernel(native_worker()))
        self.addCleanup(self.store.close)
        self.ticket = self.store.turn({"op": "start-scoped", "branch": 1, "source": survey(),
                                     "live_policy": policy(*STANDING), "replay_policy": policy()})["ticket"]
        self.publication = {"op": "publish-observation-game", "root": 20, "first": leg(self.ticket, 80, reverse=True),
                            "second": leg(self.ticket, 81), "owner": {"branch": 1, "ticket": self.ticket, "roots": ROOTS},
                            "origin": 0, "charts": []}
        self.pin = {"query": "select", "survey_game": {"world": 6, "root": 20, "component": "select"}}
        self.request = {"op": "start-environment-query", "branch": 9, "source": consumer(),
                        "query": "commit", "argument": 0, "cut": [self.pin]}
        # Isolate publication replay and game certificate checking from the
        # interleaving under test. Grant acquisition and query execution run natively.
        verifier = patch.object(observation_factor.scoped_observation, "verify_publication", return_value="fixture")
        checker = patch.object(chart_game, "solve", side_effect=lambda kernel, s, c: chart_game.analyze(s, c))
        for stub in (verifier, checker):
            stub.start()
            self.addCleanup(stub.stop)

    def revoke(self):
        self.store.turn({"op": "set-scoped-authority", "branch": 1, "ticket": self.ticket,
                         "replay_policy": policy(), "live_policy": policy()})

    def test_recut_between_solving_and_publishing_prevents_seal(self):
        def interrupt(kernel, states, charts):
            result = chart_game.analyze(states, charts)
            self.revoke()
            return result
        with patch.object(chart_game, "solve", side_effect=interrupt):
            with self.assertRaisesRegex(Refused, "changed cut"):
                self.store.turn(self.publication)
        self.assertIsNone(self.store.one("SELECT content FROM roots WHERE id='20'"))

    def test_recut_between_reading_and_committing_refuses_reached_game_only(self):
        self.store.turn(self.publication)
        candidate = environment_store._candidate
        def interrupt(*args, **kwargs):
            result = candidate(*args, **kwargs)
            self.revoke()
            return result
        with patch.object(environment_store, "_candidate", side_effect=interrupt):
            with self.assertRaisesRegex(Refused, "changed cut"):
                self.store.turn(json_words.loads(json_words.dumps(self.request)))
        self.assertIsNone(self.store.one("SELECT state FROM branches WHERE id='9'"))
        # No saved commitment was supplied, so this continuation parks before
        # touching any game method. An unused, expired pin has no authority to revoke.
        parked = dict(self.request, query="coverage")
        self.assertEqual(self.store.turn(json_words.loads(json_words.dumps(parked)))["pending"][-1],
                         ("saved", 0))
