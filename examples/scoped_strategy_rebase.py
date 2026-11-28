"""Carry a surveyor's observed support queries across five real receiving cuts.

Run with python3 examples/scoped_strategy_rebase.py on a configured Candle host.
The original issuer exits after publishing the parked return. The donor joins
only after the surveyor has selected evidence at the final cut.
"""
from collections import defaultdict, deque
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import WEST_FACT, policy, set_cut, step
from examples.scoped_itinerary import CATALOG, DONOR, HOME, MID, PORT, members
from examples.scoped_support_menu import ADDED, BRANCHES, EDITION, OLD, grants, prepare
from examples.scoped_support_strategy import strategy
from runtime import json_words
from runtime.mesh import Mesh


BRANCH = BRANCHES[-1]


def receiving_policy(alternatives, approved=None):
    live = grants(OLD, [53, alternatives])
    if approved is not None:
        live["proof_rules"][0]["row_maps"] = [dict(target=41, source=41, origin=approved, positions=[0])]
    return live


def port_strategy(desks, selected, receipt, alternatives):
    child = BRANCH + 10
    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        # PORT offers another unobserved alternative for 53 and admits the
        # historical receipt by its original theorem. No purchase has occurred.
        parked = mesh.carry_scoped(MID, BRANCH, 67, PORT, child, replay_policy=policy(WEST_FACT),
                                   live_policy=receiving_policy([*alternatives, 101], receipt["event"]))
    with Mesh({PORT: desks[PORT]}) as mesh:
        local = mesh.rebase_scoped_strategy(PORT, child, parked["ticket"], WEST_FACT, selected["archive"])
        trail = local["transport"]
        assert trail["prior_recorded_here"] is False and trail["from_id"] == selected["id"]
        assert trail["to_id"] == local["id"] != selected["id"] and trail["frontier"] is None
        assert local["archive"]["menu"]["claim"]["cases"][-1] == [53, [*alternatives, 101]]
        assert local["archive"]["past"] == selected["archive"]["past"]
        identities = [["origin", receipt["id"]], *[["fresh", DONOR, CATALOG, *WEST_FACT, i] for i in (41, 53)]]
        assert [r["option"] for r in trail["retained"]] == [name for name in identities for _ in range(2)]
    with Mesh({PORT: desks[PORT]}) as mesh:
        head = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": child})
        cold = mesh.scoped_strategy(PORT, child, head["ticket"], WEST_FACT, resume=local["id"])
        assert cold["status"] == "complete" and cold["bank"] == local["bank"] == selected["bank"]
        assert cold["id"] == local["id"] and cold["archive"] == local["archive"]
        revoked = set_cut(mesh, PORT, child, head, policy(WEST_FACT), policy())
        try:
            mesh.rebase_scoped_strategy(PORT, child, revoked["ticket"], WEST_FACT, selected["archive"])
        except ValueError as error:
            if "no remote proof donor admitted" not in str(error):
                raise
        else:
            raise AssertionError("PORT admitted a strategy after withdrawing its donor rule")
    return {"prior_vat": MID, "receiver": PORT, "prior_recorded_here": trail["prior_recorded_here"],
            "old_checkpoint": selected["id"], "local_checkpoint": cold["id"], "retained_reads": len(trail["retained"]),
            "bank_after_restart": cold["bank"], "refused_after_revocation": True}


def rebase_example(directory):
    desks = members(directory)
    program = strategy("descending")
    changes = []
    with Mesh({MID: desks[MID]}) as mesh:
        def observe(head, **options):
            return mesh.scoped_strategy(MID, BRANCH, head["ticket"], WEST_FACT, program, **options)

        def transfer(name, head, previous, *, by_id=False):
            archive = previous["archive"]
            current = mesh.rebase_scoped_strategy(MID, BRANCH, head["ticket"], WEST_FACT,
                                                  previous["id"] if by_id else archive)
            trail = current["transport"]
            # Match each accepted read to the old event at its own semantic
            # option. Renumbering can change the ordinal on the actual wire.
            past = current["archive"]["past"]
            by_option = defaultdict(deque)
            for old_read in archive["past"]:
                by_option[old_read["option"]].append(old_read)
            for retained, read in zip(trail["retained"], past, strict=True):
                assert read["option"] == retained["to"]
                assert read == dict(by_option[retained["from"]].popleft(), option=read["option"])
            assert current["archive"]["ticket"] == head["ticket"] != archive["ticket"]
            changes.append({"change": name, "epoch": head["ticket"]["epoch"], "revision": head["ticket"]["revision"],
                            "retained_reads": len(past), "unused_old_reads": trail["unused"],
                            "ordinal_moves": [[a, b] for a, b in sorted({(r["from"], r["to"]) for r in trail["retained"]})
                                              if a != b], "frontier": trail["frontier"]})
            return current

        def recut(head, alternatives, approved=None):
            return set_cut(mesh, MID, BRANCH, head, policy(WEST_FACT), receiving_policy(alternatives, approved))

        base = mesh.invoke(MID, {"op": "reopen-scoped", "branch": BRANCH})
        old = observe(base)
        assert old["status"] == "complete" and old["bank"]["fresh"] == []
        approvals = old["archive"]["menu"]["offers"]
        assert sorted(a["ticket"]["epoch"] for a in approvals) == [0, 2]
        newest = max(approvals, key=lambda a: a["ticket"]["epoch"])
        assert old["bank"]["origins"] == [newest["id"]]

        grown = step(mesh, MID, BRANCH, base, edition=EDITION)
        assert grown["event"]["claims"] == [[41, *WEST_FACT], [53, *WEST_FACT]]
        extra = transfer("activate case 53", grown, old, by_id=True)
        frontier = extra["transport"]["frontier"]
        assert extra["status"] == "suspended" and len(extra["archive"]["past"]) == 6
        assert frontier["reason"] == "new-option" and frontier["before"] is None
        assert frontier["option"] == ["fresh", DONOR, CATALOG, *WEST_FACT, 53]
        assert extra["pending"] == {"option": 3, "op": "caseAt", "arg": 0}
        complete = observe(grown, resume=extra["id"])
        bank = {"origins": [newest["id"]], "fresh": [53]}
        assert complete["status"] == "complete" and complete["bank"] == bank

        expanded = [*ADDED[1], 99]
        extended_cut = recut(grown, expanded)
        same = transfer("append unread alternative 99", extended_cut, complete)
        assert same["status"] == "complete" and same["bank"] == bank
        assert len(same["archive"]["past"]) == 8 and same["transport"]["frontier"] is None

        pinned_cut = recut(extended_cut, expanded, newest["event"])
        pinned = transfer("accept only the later approval of 41", pinned_cut, same)
        assert pinned["status"] == "complete" and pinned["bank"] == bank
        assert len(pinned["archive"]["past"]) == 6 and pinned["transport"]["unused"] == 2
        assert pinned["transport"]["frontier"] is None
        relocated = {(r["from"], r["to"]) for r in pinned["transport"]["retained"] if r["option"][0] == "fresh"}
        assert relocated == {(2, 1), (3, 2)}

        shuffled_cut = recut(pinned_cut, [1, 89, 88], newest["event"])
        interrupted = transfer("replace the observed alternative 88 by 89", shuffled_cut, pinned)
        frontier = interrupted["transport"]["frontier"]
        assert frontier["reason"] == "changed-answer" and len(interrupted["archive"]["past"]) == 5
        ask = {"option": 2, "op": "alternative", "arg": [53, 1]}
        assert interrupted["pending"] == ask and frontier["before"] == dict(ask, reply=[True, 88])
        assert frontier["after"] == dict(ask, reply=[True, 89])
        failed = observe(shuffled_cut, resume=interrupted["id"])
        assert failed["status"] == "uncovered" and failed["remaining"] == [53]
        assert failed["archive"]["menu"]["cases"][-1]["can_request"] and failed["bank"]["fresh"] == []

        restored_cut = recut(shuffled_cut, expanded, newest["event"])
        retry = transfer("restore the observed alternative at a later epoch", restored_cut, failed)
        frontier = retry["transport"]["frontier"]
        assert frontier["reason"] == "changed-answer" and frontier["after"] == dict(ask, reply=[True, 88])
        chosen = observe(restored_cut, resume=retry["id"])
        assert chosen["status"] == "complete" and chosen["bank"] == bank

    foreign = port_strategy(desks, chosen, newest, expanded)
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        token = mesh.send_scoped_strategy(MID, BRANCH, restored_cut["ticket"], WEST_FACT, program, resume=chosen["id"])
        paid = mesh.receive_scoped_transport(token)
        assert paid["status"] == "ground-admitted" and paid["origins"] == [newest["id"]]
        assert paid["reused"] == [41] and paid["requested"] == [53] and paid["claim"]["cases"] == [OLD, [53, expanded]]

    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        answered = step(mesh, MID, BRANCH, paid)
        assert answered["status"] == "answered"
        onward = mesh.carry_scoped(MID, BRANCH, 66, PORT, BRANCH, replay_policy=policy(WEST_FACT), live_policy=policy())
    with Mesh({PORT: desks[PORT]}) as mesh:
        cold = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": BRANCH})
        assert cold == onward
        asked = step(mesh, PORT, BRANCH, cold)
        reading = step(mesh, PORT, BRANCH, asked)
        done = step(mesh, PORT, BRANCH, reading)
        assert done["event"]["value"] == [[HOME, 2], 91] and asked["event"]["question"][-1] == 90
    return {"changes": changes, "foreign_strategy": foreign, "blocked_cases": failed["remaining"], "donor_cases": paid["requested"],
            "proof_origin": newest["id"], "next_tile": 90, "client_result": done["event"]["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as scratch:
        directory = Path(scratch)
        prepare(directory)
        print(json_words.dumps(rebase_example(directory), indent=2))
