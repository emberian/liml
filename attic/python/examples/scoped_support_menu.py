"""Fund a parked survey return from an earlier witness or ask the donor again.

Run with python3 examples/scoped_support_menu.py on a configured Candle host.
The receiver has two independent approvals of case 41, issued before and
after a new grant. Case 53 first appears at the receiving station.
"""
from contextlib import closing
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import FAMILY, WEST_FACT, policy, set_cut, source as survey, step
from examples.scoped_itinerary import CATALOG, DONOR, HOME, MID, PORT, clearance, members
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram
from runtime.scoped_supports import minimal_extensions
from runtime.scoped_warrant_trace import receipt_id


OLD = [41, [88]]
ADDED = [53, [1, 88]]
EDITION = [*FAMILY[:2], 1, [*FAMILY[3], [ADDED[0], *FAMILY[3][0][1:]]]]
BRANCHES = (3, 4, 5)


def grants(*cases):
    return dict(policy(), proof_rules=[{"ground": WEST_FACT[:2], "provider": {"world": DONOR, "root": CATALOG},
                                        "cases": list(cases)}])


def client():
    source = survey()
    # Consider 41's first recorded approval. Its issuing world distinguishes a
    # fresh purchase on this receiver from a carried approval at epoch zero.
    world = {"itinerary": ["clearance", 41, 0, "world"]}
    epoch = {"itinerary": ["clearance", 41, 0, "epoch"]}
    origin = {"pair": [world, epoch]}
    next_tile = {"add": [var("clearance"), epoch]}
    tail = call("measure", next_tile, "reading", {"return": {"pair": [origin, var("reading")]}})
    body = call("survey", var("tile"), "clearance", tail)
    prog = OperationProgram.compile({"tile": "Nat"}, {"survey": ("Nat", FAMILY), "measure": ("Nat", "Nat")},
                                    ("Pair", ("Pair", "Nat", "Nat"), "Nat"), body)
    source["client"]["program"] = prog.source()
    return source


def prepare(directory):
    desks = members(directory)
    with Mesh({w: desks[w] for w in (HOME, MID, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [WEST_FACT[-1]]})
        parked = clearance(mesh, 1, client(), grants(OLD))
        assert parked["status"] == "family-wait"

        def purchase(head):
            token = mesh.send_scoped_ground(HOME, 1, head["ticket"], WEST_FACT)
            receipt = mesh.receive_scoped_ground(token)
            assert receipt["status"] == "ground-admitted" and receipt["claim"]["cases"] == [OLD]
            return receipt

        first = purchase(parked)
        closed = set_cut(mesh, HOME, 1, first, policy(WEST_FACT), policy())
        reopened = set_cut(mesh, HOME, 1, closed, policy(WEST_FACT), grants(OLD))
        second = purchase(reopened)
        assert first["ticket"]["revision"] == second["ticket"]["revision"]
        assert [first["ticket"]["epoch"], second["ticket"]["epoch"]] == [0, 2]
        assert first["event_sha256"] != second["event_sha256"]
        for branch in BRANCHES:
            mesh.carry_scoped(HOME, 1, 61, MID, branch, replay_policy=policy(WEST_FACT),
                              live_policy=grants(OLD, ADDED))
    return [payment["event_sha256"] for payment in (first, second)]


def banks(menu, historical):
    by_event = {row["event"]: row for row in menu["offers"]}
    assert set(by_event) == set(historical)
    offers = [by_event[event] for event in historical]
    assert [o["ticket"]["epoch"] for o in offers] == [0, 2]
    old_ids = [o["id"] for o in offers]
    options = {row["label"]: row for row in menu["cases"]}
    assert set(options[41]["origins"]) == set(old_ids) and options[41]["can_request"]
    assert options[53] == {"label": 53, "origins": [], "can_request": True}
    empty = {"origins": [], "fresh": []}
    expected = [{"origins": [key], "fresh": [53]} for key in old_ids] + [{"origins": [], "fresh": [41, 53]}]
    assert sorted(minimal_extensions(menu, empty), key=json_words.dumps) == sorted(expected, key=json_words.dumps)
    return expected


def fund(directory, historical):
    desks = members(directory)
    settled = []
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        for index, branch in enumerate(BRANCHES):
            held = mesh.invoke(MID, {"op": "reopen-scoped", "branch": branch})
            grown = step(mesh, MID, branch, held, edition=EDITION)
            assert grown["event"]["claims"] == [[41, *WEST_FACT], [53, *WEST_FACT]]
            query = {"op": "scoped-support-menu", "branch": branch, "ticket": grown["ticket"], "fact": WEST_FACT}
            menu = mesh.invoke(MID, query)
            assert not menu["covered"] and menu["remaining"] == [41, 53]
            choices = banks(menu, historical)
            chosen = choices[index]
            assert mesh.invoke(MID, dict(query, bank=chosen))["covered"]
            if index == 0:
                short = mesh.invoke(MID, dict(query, bank={"origins": chosen["origins"], "fresh": []}))
                assert not short["covered"] and short["remaining"] == [53]
                prepare = dict(query, op="prepare-scoped-transport")
                a, b = (mesh.invoke(MID, dict(prepare, bank=bank)) for bank in choices[:2])
                assert a["claim"]["cases"] == b["claim"]["cases"] == [ADDED]
                assert a["claim"]["scope"] != b["claim"]["scope"] and a["slot"] != b["slot"]
            token = mesh.send_scoped_transport(MID, branch, grown["ticket"], WEST_FACT, bank=chosen)
            assert token["remote"]
            if index == 0:
                assert token["slot"] == a["slot"]
            paid = mesh.receive_scoped_transport(token)
            assert paid["status"] == "ground-admitted" and paid["requested"] == chosen["fresh"]
            assert paid["origins"] == chosen["origins"] and paid["reused"] == ([41] if index < 2 else [])
            settled.append(paid)

    # Verify the donor's own issued answers independently of the receiving menu.
    with closing(sqlite3.connect(f"file:{directory / f'{DONOR}.sqlite'}?mode=ro", uri=True)) as db:
        for branch, paid in zip(BRANCHES, settled):
            row, = db.execute("SELECT reply FROM witness_answers WHERE caller=? AND branch=?",
                              (str(MID), str(branch))).fetchall()
            offer = json_words.loads(row[0])
            asked = offer["question"]["claim"]["cases"]
            assert asked == ([ADDED] if paid["origins"] else [OLD, ADDED])
            assert offer["witness"] == WEST_FACT[-1]
            assert any(node["event_sha256"] == offer["proof"]["event_sha256"] for node in paid["proof"]["nodes"])
    return settled


def continue_onward(directory, historical, settled):
    desks = members(directory)
    moved = []
    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        for branch, paid, old_event in zip(BRANCHES, settled, [*historical, None]):
            answered = step(mesh, MID, branch, paid)
            assert answered["status"] == "answered" and answered["event"]["row"][-1] == WEST_FACT[-1]
            root = branch + 61
            child = branch + 10
            onward = mesh.carry_scoped(MID, branch, root, PORT, child,
                                       replay_policy=policy(WEST_FACT), live_policy=policy())
            seal = mesh.invoke(MID, {"op": "root-info", "root": root})["archive"]
            records = {receipt_id(record): record for record in seal["ground_origins"]}
            end, = seal["image"]["turns"][-1]["family_origins"]
            derivation = records[end]["derivation"]
            assert derivation["sources"] == paid["origins"]
            events = [records[key]["proof"]["event_sha256"] for key in derivation["sources"]]
            assert events == ([old_event] if old_event is not None else [])
            moved.append((child, onward))

    results = []
    # Only the onward custodian is running when the client inspects case 41.
    with Mesh({PORT: desks[PORT]}) as mesh:
        for (child, onward), paid, expected in zip(moved, settled, ((HOME, 0), (HOME, 2), (MID, 0))):
            cold = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": child})
            assert cold == onward
            received = mesh.invoke(PORT, {"op": "inspect", "branch": child})
            assert received["image"]["turns"][-1]["family_origins"] == [receipt_id(paid)]
            asked = step(mesh, PORT, child, cold)
            assert asked["status"] == "asked"
            reading = step(mesh, PORT, child, asked)
            done = step(mesh, PORT, child, reading)
            origin, result = done["event"]["value"]
            assert tuple(origin) == expected and asked["event"]["question"][-1] == WEST_FACT[-1] + expected[1]
            assert reading["status"] == "answered" and done["status"] == "done"
            assert result == asked["event"]["question"][-1] + 1
            results.append({"selected_origins": paid["origins"], "donor_cases": paid["requested"],
                            "observed_world_epoch": origin, "next_tile": asked["event"]["question"][-1],
                            "reading": result})
    return results


def run(directory):
    historical = prepare(directory)
    settled = fund(directory, historical)
    return {"historical_events": historical,
            "minimal_banks": [{"origins": paid["origins"], "fresh": paid["requested"]} for paid in settled],
            "flights": continue_onward(directory, historical, settled)}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
