"""A parked return issues only the support request selected by its receiving rule."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest
from unittest.mock import patch

from cake.replay import native_worker
from examples.scoped_family import EXTRA_FACT, FAMILY, GROWN, WEST_FACT, policy, set_cut, step, survey_return
from examples.scoped_operation import call, var
from runtime import scoped_strategy_program
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store
from runtime.operation_program import OperationProgram


OWNER, DONOR, BRANCH = 4, 9, 1
CASES = [[41, [7, 88]], [53, [1, 88]]]
EDITION = [*FAMILY[:2], 1, [*FAMILY[3], [53, *FAMILY[3][0][1:]]]]


def strategy(exclude_second=False):
    optional = ("Pair", "Bool", "Nat")
    operations = {"caseAt": ("Nat", optional), "alternative": (("Pair", "Nat", "Nat"), optional)}
    label = {"snd": var("site")}
    matches = {"eq": [{"snd": var("choice")}, var("witness")]}
    enabled = {"if": [{"eq": [label, 41]}, matches, False]} if exclude_second else matches
    accept = {"return": {"pair": [enabled, label]}}
    body = call("caseAt", 0, "site", call("alternative", {"pair": [label, 1]}, "choice", accept))
    return {"order": "ascending", "program": OperationProgram.compile(
        {"witness": "Nat"}, operations, optional, body).source()}


def proof_policy(source):
    rule = {"ground": WEST_FACT[:2], "provider": {"world": DONOR, "root": 17}, "cases": CASES}
    if source is not None:
        rule["strategy"] = source
    return dict(policy(), proof_rules=[rule])


class ScopedStrategyStore(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.members = {w: local_member(w, Path(directory.name) / f"{w}.db") for w in (OWNER, DONOR)}
        self.source = strategy()
        with Mesh(self.members) as mesh:
            parked = survey_return(mesh, OWNER, BRANCH, 0, proof_policy(self.source))
            grown = step(mesh, OWNER, BRANCH, parked, edition=EDITION)
            self.assertEqual(grown["event"]["claims"], [[41, *WEST_FACT], [53, *WEST_FACT]])
            self.ticket = grown["ticket"]
            # A donor with a genuine catalogue and no matching witness answers
            # negatively. This exercises issuance independently of Candle availability.
            mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 17, "candidates": [7]})

    def test_saved_resident_replays_its_dependent_queries_and_issues_one_request(self):
        args = OWNER, BRANCH, self.ticket, WEST_FACT
        with Mesh(self.members) as mesh:
            first = mesh.scoped_strategy(*args, fuel=1)
            self.assertEqual(first["status"], "suspended")
            self.assertEqual(first["archive"]["past"], [
                {"option": 0, "op": "caseAt", "arg": 0, "reply": [True, 41]}])
            self.assertEqual(first["pending"], {"option": 0, "op": "alternative", "arg": [41, 1]})
            saved = first["id"]

        with Mesh(self.members) as mesh:
            still = mesh.scoped_strategy(*args, resume=saved, fuel=0)
            self.assertEqual(still, first)
            second = mesh.scoped_strategy(*args, resume=saved, fuel=2)
            self.assertEqual(second["status"], "suspended")
            self.assertEqual(second["pending"], {"option": 1, "op": "alternative", "arg": [53, 1]})
            complete = mesh.scoped_strategy(*args, resume=second["id"])
            bank = {"origins": [], "fresh": [41, 53]}
            self.assertEqual((complete["status"], complete["remaining"], complete["bank"]), ("complete", [], bank))
            self.assertEqual(complete, mesh.scoped_strategy(*args, self.source))
            for i, label in enumerate((41, 53)):
                self.assertEqual(complete["archive"]["past"][2 * i + 1],
                                 {"option": i, "op": "alternative", "arg": [label, 1], "reply": [True, 88]})

        with Mesh(self.members) as mesh:
            registered = mesh.send_scoped_strategy(*args, resume=complete["id"])
            implicit = mesh.send_scoped_transport(*args)
            asserted = mesh.send_scoped_transport(*args, bank=bank)
            self.assertTrue(registered["remote"])
            self.assertEqual(registered, implicit)
            self.assertEqual(registered, asserted)
            refused = mesh.receive_scoped_transport(registered)
            self.assertEqual((refused["status"], refused["requested"]), ("ground-unavailable", [41, 53]))
            self.assertEqual(mesh.receive_scoped_transport(implicit), dict(refused, duplicate=True))
            state = mesh.invoke(OWNER, {"op": "inspect", "branch": BRANCH})
            issued = [e for e in state["events"] if e["op"] == "issue-scoped-strategy"]
            self.assertEqual(len(issued), 1)
            self.assertEqual((issued[0]["slot"], issued[0]["run"], issued[0]["bank"]),
                             (registered["slot"], complete["id"], bank))
            self.assertEqual(mesh.invoke(OWNER, {"op": "reopen-scoped", "branch": BRANCH})["ticket"], self.ticket)

    def test_claimed_history_and_a_different_cover_cannot_override_the_mounted_program(self):
        args = OWNER, BRANCH, self.ticket, WEST_FACT
        with Mesh(self.members) as mesh:
            result = mesh.scoped_strategy(*args, fuel=2)
            for key, value in (("arg", [53, 1]), ("reply", [True, 41]), ("option", 1)):
                forged = deepcopy(result["archive"])
                forged["past"][1][key] = value
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "strategy history"):
                    mesh.send_scoped_strategy(*args, resume=forged)
            crossed = deepcopy(result["archive"])
            crossed["menu"]["cases"][0]["can_request"] = False
            with self.assertRaisesRegex(ValueError, "checkpoint"):
                mesh.scoped_strategy(*args, resume=crossed)
            with self.assertRaisesRegex(ValueError, "checkpoint"):
                mesh.scoped_strategy(*args, resume="f" * 64)
            with self.assertRaisesRegex(ValueError, "mounted"):
                mesh.send_scoped_strategy(*args, strategy(exclude_second=True))
            with self.assertRaisesRegex(ValueError, "bank"):
                mesh.send_scoped_transport(*args, bank={"origins": [], "fresh": [53, 41]})

            replacement = strategy(exclude_second=True)
            earlier = mesh.invoke(OWNER, {"op": "inspect-scoped", "branch": BRANCH})
            new = set_cut(mesh, OWNER, BRANCH, earlier, policy(WEST_FACT), proof_policy(replacement))
            latest = OWNER, BRANCH, new["ticket"], WEST_FACT
            with self.assertRaisesRegex(ValueError, "stale"):
                mesh.send_scoped_strategy(*args, resume=result["id"])
            with self.assertRaisesRegex(ValueError, "mounted|checkpoint"):
                mesh.scoped_strategy(*latest, resume=result["id"])
            decision = mesh.scoped_strategy(*latest)
            self.assertEqual((decision["status"], decision["remaining"]), ("uncovered", [53]))
            with self.assertRaisesRegex(ValueError, "outstanding"):
                mesh.send_scoped_transport(*latest, bank={"origins": [], "fresh": [41, 53]})
            with self.assertRaisesRegex(ValueError, "mounted|strategy"):
                mesh.send_scoped_ground(*latest)
            state = mesh.invoke(OWNER, {"op": "inspect", "branch": BRANCH})
            self.assertFalse(any(e["op"] == "issue-scoped-strategy" for e in state["events"]))
            self.assertEqual(mesh.invoke(OWNER, {"op": "inspect-scoped", "branch": BRANCH}), new)


class ScopedStrategyRuleScope(unittest.TestCase):
    def test_mount_applies_to_its_ground_rule_and_leaves_other_rules_available(self):
        live = proof_policy(strategy())
        live["proof_rules"].append({"ground": EXTRA_FACT[:2], "provider": {"world": DONOR, "root": 17},
                                    "cases": [[52, [1, EXTRA_FACT[-1]]]]})
        with TemporaryDirectory() as directory:
            members = {w: local_member(w, Path(directory) / f"{w}.db") for w in (OWNER, DONOR)}
            with Mesh(members) as mesh:
                mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 17, "candidates": [7]})
                parked = survey_return(mesh, OWNER, BRANCH, 0, live)
                waiting = step(mesh, OWNER, BRANCH, parked, edition=GROWN)
                self.assertEqual(waiting["event"]["missing"], [WEST_FACT, EXTRA_FACT])
                cut = OWNER, BRANCH, waiting["ticket"]
                with self.assertRaisesRegex(ValueError, "mounted"):
                    mesh.send_scoped_ground(*cut, WEST_FACT)
                with self.assertRaisesRegex(ValueError, "source|mount"):
                    mesh.scoped_strategy(*cut, EXTRA_FACT)
                token = mesh.send_scoped_ground(*cut, EXTRA_FACT)
                reply = mesh.receive_scoped_ground(token)
                self.assertEqual((reply["status"], reply["fact"]), ("ground-unavailable", EXTRA_FACT))
                self.assertEqual(reply["claim"]["cases"], [[52, [1, EXTRA_FACT[-1]]]])


class ScopedStrategyReservationRace(unittest.TestCase):
    def test_replaced_mount_cannot_issue_and_concurrent_retries_share_one_reservation(self):
        owner, branch, label = 71, 1, 41
        cases = [[label, [WEST_FACT[-1]]]]

        def mount(enabled):
            program = {"inputs": {"label": "Nat"}, "operations": {"covers": ["Nat", "Bool"]},
                       "result": ["Pair", "Bool", "Nat"],
                       "body": {"perform": {"op": "covers", "arg": {"param": "label"}, "bind": "valid",
                                            "then": {"return": {"pair": [{"param": "valid"} if enabled else False, 0]}}}}}
            rule = {"ground": WEST_FACT[:2], "provider": {"world": 72, "root": 12}, "cases": cases,
                    "strategy": {"order": "ascending", "program": program}}
            return dict(policy(), proof_rules=[rule])

        with TemporaryDirectory() as directory:
            db = Path(directory) / "owner.db"
            binary = native_worker()

            def invoke(req):
                with closing(Store(db, owner, NativeKernel(binary))) as store:
                    return store.turn(dict(branch=branch, **req))

            def counts():
                with closing(sqlite3.connect(db)) as sql:
                    return tuple(sql.execute(f"SELECT count(*) FROM {table} WHERE branch=?", (str(branch),)).fetchone()[0]
                                 for table in ("scoped_strategy_runs", "scoped_strategy_issues", "scoped_ground_transports"))

            member = local_member(owner, db)
            member["argv"].extend(["--kernel", str(binary)])
            with Mesh({owner: member}) as mesh:
                parked = survey_return(mesh, owner, branch, 0, mount(True))
            command = dict(op="prepare-scoped-transport", ticket=parked["ticket"], fact=WEST_FACT)
            native = scoped_strategy_program.advance
            decided, release = Event(), Event()

            def compute(*args, **kwargs):
                result = native(*args, **kwargs)
                self.assertEqual(result["status"], "complete")
                self.assertEqual(result["bank"], {"origins": [], "fresh": [label]})
                self.assertEqual(result["past"], [{"option": 0, "op": "covers", "arg": label, "reply": True}])
                return result

            def pause(*args, **kwargs):
                result = compute(*args, **kwargs)
                decided.set()
                if not release.wait(20):
                    raise TimeoutError("strategy publication was not released")
                return result

            def set_rule(ticket, enabled):
                return invoke(dict(op="set-scoped-authority", ticket=ticket,
                                   replay_policy=policy(), live_policy=mount(enabled)))

            with ThreadPoolExecutor(max_workers=2) as callers, patch.object(scoped_strategy_program, "advance", pause):
                pending = callers.submit(invoke, command)
                try:
                    if not decided.wait(10):
                        if pending.done():
                            pending.result()
                        self.fail("mounted strategy did not finish its native decision")
                    changed = callers.submit(set_rule, parked["ticket"], False).result(timeout=10)
                finally:
                    release.set()
                with self.assertRaisesRegex(ValueError, "stale|authority"):
                    pending.result(timeout=10)
            self.assertEqual(counts(), (0, 0, 0))
            self.assertEqual(invoke(dict(op="reopen-scoped")), changed)
            with self.assertRaisesRegex(ValueError, "stale|authority"):
                invoke(command)
            with self.assertRaisesRegex(ValueError, "outstanding"):
                invoke(dict(command, ticket=changed["ticket"]))
            self.assertEqual(counts(), (0, 0, 0))

            restored = set_rule(changed["ticket"], True)
            fresh = dict(command, ticket=restored["ticket"])
            both_finished = Barrier(2)

            def meet(*args, **kwargs):
                result = compute(*args, **kwargs)
                both_finished.wait(timeout=10)
                return result

            with ThreadPoolExecutor(max_workers=2) as callers, patch.object(scoped_strategy_program, "advance", meet):
                pending = [callers.submit(invoke, fresh) for _ in range(2)]
                first, second = [job.result(timeout=20) for job in pending]
            self.assertEqual(first, second)
            self.assertEqual(first["claim"]["cases"], cases)
            self.assertEqual(invoke(fresh), first)
            self.assertEqual(counts(), (1, 1, 1))
            events = [e["op"] for e in invoke(dict(op="inspect"))["events"]]
            self.assertEqual(events.count("prepare-scoped-transport"), 1)
            self.assertEqual(events.count("issue-scoped-strategy"), 1)


if __name__ == "__main__":
    unittest.main()
