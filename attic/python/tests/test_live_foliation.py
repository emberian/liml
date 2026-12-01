"""A second resident changes the cut while a real builder is still suspended."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.refoliate import (
    CALENDAR, EXTENDED, GROUP, HISTORY, PORTABLE, RELEASE_SIGNAL, REVIEW,
    STABLE, WORLD, ask, at, change, members_at, new_clock, prepare, publish_extension,
    publish_clock, release_events, start_builder, write_repair_request,
)
from runtime.mesh import Mesh


class LiveFoliationTests(unittest.TestCase):
    def test_rebased_universal_and_existential_have_different_live_obligations(self):
        with TemporaryDirectory() as folder:
            members = members_at(folder)
            with Mesh(members) as mesh:
                prepare(mesh, pending_birth=True)
                historical, outstanding = start_builder(mesh, 1, 50)
                self.assertEqual(historical["cut"], [10, 11])
                self.assertEqual(historical["members"], [11])
                self.assertTrue(historical["ready"])
                self.assertEqual(historical["covered"], [STABLE])
                self.assertEqual(historical["missing"], [])
                self.assertEqual(outstanding[3:], RELEASE_SIGNAL[:-1])
                start_builder(mesh, 2, 51, "any")

                # The newly born report's initial time is three. Extension alone
                # at cutoff one cannot create an obligation for that report.
                publish_extension(mesh)
                default_clock = change(mesh, 1, 100, {"event": "previous"}, history=EXTENDED)
                self.assertEqual(default_clock["members"], [11])
                self.assertTrue(default_clock["ready"])
                current = change(mesh, 1, 101, new_clock(), history=EXTENDED)
                self.assertEqual(current["cut"], [10, 11, 12])
                self.assertEqual(current["members"], [11, 12])
                self.assertEqual(current["covered"], [STABLE])
                self.assertEqual(current["missing"], [PORTABLE])
                self.assertFalse(current["ready"])
                # Same method, argument and result at the other immutable root
                # still leaves the fresh compatibility check unfilled.
                self.assertEqual(STABLE[2:], PORTABLE[2:])
                self.assertNotEqual(STABLE[1], PORTABLE[1])
                some = change(mesh, 2, 102, new_clock(), history=EXTENDED)
                self.assertTrue(some["ready"])
                self.assertEqual(some["covered"], [STABLE])

                parked = at(mesh, "inspect", branch=1)
                self.assertEqual(parked["pending"], outstanding)
                self.assertEqual(parked["proposal"]["historical"], historical)
                self.assertEqual(parked["pc"], 2)

            # All three member processes are restarted. The pending ordinary
            # answer, the proposal, and the distinct observer are durable.
            with Mesh(members) as mesh:
                self.assertEqual(mesh.advance(WORLD, 1)["question"], outstanding)
                blocked = mesh.advance(WORLD, 1)
                self.assertEqual(blocked["op"], "obligations")
                self.assertEqual(blocked["missing"], [PORTABLE])
                self.assertEqual(at(mesh, "inspect", branch=1)["pc"], 3)
                self.assertIsNone(at(mesh, "target", key=50))

                mesh.advance(WORLD, 2)
                committed = mesh.advance(WORLD, 2)
                self.assertEqual(committed["op"], "regraft")
                self.assertEqual(committed["target"]["version"], 1)
                self.assertEqual(at(mesh, "target", key=51)["value"], 2027)

                # The question is built from the returned residual. Only the
                # producer receives it. Neither run sets a host 'ready' flag.
                at(mesh, "request-evidence", branch=1, demand=blocked["missing"][0])
                row = mesh.advance(WORLD, 1)["statement"]
                self.assertEqual(row[3:], PORTABLE)
                self.assertEqual(mesh.invoke(REVIEW, {"op": "explain", "question": row[:7]}), row)
                revision = at(mesh, "inspect", branch=1)["proposal"]
                self.assertEqual(revision["historical"], historical)
                self.assertTrue(revision["current"]["ready"])
                self.assertEqual(revision["current"]["missing"], [])
                repaired = Path(folder) / "repaired.json"
                write_repair_request(mesh, 1, repaired)
                request = json.loads(repaired.read_text())
                self.assertEqual(request["targets"], [STABLE, PORTABLE])
                self.assertEqual([fact[3:] for fact in request["statements"]],
                                 [STABLE, RELEASE_SIGNAL, PORTABLE])
                self.assertEqual(request["missing"], [])

                at(mesh, "revoke", branch=1, key=50)
                at(mesh, "grant", branch=1, key=50)
                refusal = mesh.advance(WORLD, 1)
                self.assertEqual((refusal["op"], refusal["reason"]), ("refused", "revoked"))
                self.assertIsNone(at(mesh, "target", key=50))
                self.assertEqual(at(mesh, "inspect", branch=1)["proposal"]["historical"], historical)

    def test_incomparable_clocks_and_invalid_change_are_observable(self):
        with TemporaryDirectory() as folder, Mesh(members_at(folder)) as mesh:
            prepare(mesh)
            old, pending = start_builder(mesh, 4, 60)
            # A collision with the source event violates one edge even though
            # the other edges respect the proposed clock.
            invalid = {"if": [{"eq": [{"event": "site"}, 2]}, 0, {"event": "previous"}]}
            at(mesh, "allow-observer", branch=4, editor=104)
            before = at(mesh, "inspect", branch=4)
            with self.assertRaises(ValueError):
                change(mesh, 4, 104, invalid, authorize=False)
            self.assertEqual(at(mesh, "inspect", branch=4), before)

            # The policy now delays the old report and advances its concurrent
            # peer. The two legal downward-closed cuts contain different events.
            def want_site(n):
                return {"eq": [{"event": "site"}, n]}
            rank = {"if": [want_site(1), 3,
                           {"if": [want_site(2), {"field": [0, "answer"]}, {"event": "previous"}]}]}
            changed = change(mesh, 4, 105, rank)
            self.assertEqual(set(old["cut"]) - set(changed["cut"]), {11})
            self.assertEqual(set(changed["cut"]) - set(old["cut"]), {12})
            self.assertEqual(changed["covered"], [])
            self.assertEqual(changed["missing"], [PORTABLE])
            self.assertEqual(at(mesh, "tick", branch=4)["question"], pending)

            # An unauthorized resident could make the unproved universal
            # vacuously true by moving all events beyond the chosen horizon.
            untrusted = {"add": [{"event": "previous"}, 5]}
            before = at(mesh, "inspect", branch=4)
            with self.assertRaises(ValueError):
                change(mesh, 4, 107, untrusted, authorize=False)
            self.assertEqual(at(mesh, "inspect", branch=4), before)

            # Another resident runs a relative clock over the currently
            # installed one. Reverting to publication times would revive 11.
            same = change(mesh, 4, 106, {"event": "previous"})
            self.assertEqual(same["cut"], changed["cut"])
            self.assertEqual(same["ranks"], changed["ranks"])
            self.assertEqual(at(mesh, "inspect", branch=4)["proposal"]["historical"], old)

    def test_scheduled_leaf_transform_is_an_emitted_open_resident(self):
        with TemporaryDirectory() as folder, Mesh(members_at(folder)) as mesh:
            prepare(mesh)
            # A second group-7 report at time zero is inside the prefix at
            # level one. A leaf observer must exclude that report.
            ledger = release_events(True)
            ledger["events"].append(dict(id=15, time=0, site=5, group=GROUP, demand=STABLE))
            # Two platform events can ask for exactly the same report.
            ledger["events"].append(dict(id=16, time=3, site=2, group=GROUP, demand=PORTABLE))
            at(mesh, "publish-history", root=EXTENDED, parent=HISTORY, **ledger)
            at(mesh, "start", branch=9, program=[
                ask(STABLE),
                {"stage": dict(history=EXTENDED, level=1, group=GROUP, quantifier="any",
                               view="leaf", key=69, value=99, cite=[0])},
                {"regraft": {}},
            ])
            at(mesh, "grant", branch=9, key=69)
            mesh.advance(WORLD, 9)
            old = mesh.advance(WORLD, 9)["historical"]

            # An entirely separate origin produces executable source. The
            # planting branch supplies which waiting observer to transform.
            emission = publish_clock(mesh, 77)
            self.assertEqual(emission["citations"][0][3:], CALENDAR)
            at(mesh, "plant", branch=109, form=emission["form"])
            self.assertEqual(mesh.advance(WORLD, 109), {"op": "need", "params": ["recipient"]})
            at(mesh, "fill", branch=109, bindings={"recipient": 9})
            at(mesh, "allow-observer", branch=9, editor=109)
            live = mesh.advance(WORLD, 109)["current"]
            self.assertIn(15, old["cut"])
            self.assertEqual(old["members"], [11])
            self.assertEqual(live["members"], [11, 12, 16])
            self.assertEqual(live["covered"], [STABLE])
            output = Path(folder) / "due.json"
            write_repair_request(mesh, 9, output)
            request = json.loads(output.read_text())
            self.assertEqual(request["targets"], [STABLE, PORTABLE, PORTABLE])
            self.assertEqual(request["missing"], [PORTABLE])
            self.assertEqual(request["statements"], old["witnesses"])


if __name__ == "__main__":
    unittest.main()
