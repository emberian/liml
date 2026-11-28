"""Resume a surveyor's support-selection program at an independent receiver.

Run with python3 examples/scoped_support_strategy.py on a configured Candle host.
The two programs inspect the same earlier approvals and the same new case.
Their choices determine which tile the client samples after its next handoff.
"""
from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import WEST_FACT, step
from examples.scoped_itinerary import DONOR, MID, members
from examples.scoped_operation import call, var
from examples.scoped_support_menu import ADDED, BRANCHES, EDITION, continue_onward, prepare
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


OPTION = ("Pair", "Bool", "Nat")


def strategy(order):
    """Return a source-authored `(admit option, priority)` computation."""
    inputs = {"issuer_epoch": "Nat"}
    operations = {"caseAt": ("Nat", OPTION)}
    label = {"snd": var("site")}
    decline = {"return": {"pair": [False, 0]}}
    if order == "ascending":
        # Prefer the oldest approval of 41. For 53, admit a prospective donor
        # request. originWord returns a word only for an archived receipt.
        operations["originWord"] = ("Nat", OPTION)
        admitted = {"if": [{"fst": var("origin")}, {"eq": [label, 41]}, {"eq": [label, 53]}]}
        inspect = call("originWord", 0, "origin", {"return": {"pair": [admitted, var("issuer_epoch")]}})
    elif order == "descending":
        # This survey method uses the first alternative on an old approval,
        # and the corroborating (second) alternative on a prospective purchase.
        # The index is meaningful in the receiver's current edition.
        inputs.update(fresh="Bool", witness="Nat")
        operations["alternative"] = (("Pair", "Nat", "Nat"), OPTION)
        address = {"pair": [label, {"if": [var("fresh"), 1, 0]}]}
        matches = {"eq": [{"snd": var("cell")}, var("witness")]}
        inspect = call("alternative", address, "cell", {"if": [{"fst": var("cell")},
                       {"return": {"pair": [matches, var("issuer_epoch")]}}, decline]})
    else:
        raise ValueError("unknown survey strategy")
    body = call("caseAt", 0, "site", {"if": [{"fst": var("site")}, inspect, decline]})
    return {"order": order, "program": OperationProgram.compile(inputs, operations, OPTION, body).source()}


def save_suspensions(directory):
    cuts = []
    desks = members(directory)
    with Mesh({MID: desks[MID]}) as mesh:
        for branch, order in zip(BRANCHES[:2], ("ascending", "descending"), strict=True):
            carried = mesh.invoke(MID, {"op": "reopen-scoped", "branch": branch})
            grown = step(mesh, MID, branch, carried, edition=EDITION)
            source = strategy(order)
            result = mesh.scoped_strategy(MID, branch, grown["ticket"], WEST_FACT, source, fuel=1)
            assert result["status"] == "suspended"
            archive = result["archive"]
            assert archive["past"] == [{"option": 0, "op": "caseAt", "arg": 0, "reply": [True, 41]}]
            next_op = "originWord" if order == "ascending" else "alternative"
            assert result["pending"]["op"] == next_op and result["pending"]["option"] == 0
            cuts.append({"branch": branch, "source": source, "ticket": grown["ticket"], "archive": archive})
    path = directory / "strategy-suspensions.json"
    path.write_text(json_words.dumps(cuts), encoding="utf-8")
    return path


def resume_suspensions(directory, path):
    cuts = json_words.loads(path.read_text(encoding="utf-8"))
    desks = members(directory)
    with Mesh({MID: desks[MID]}) as mesh:
        for cut in cuts:
            args = MID, cut["branch"], cut["ticket"], WEST_FACT, cut["source"]
            parked = cut["archive"]
            for field, changed in (("reply", [True, 53]), ("option", 1)):
                forged = deepcopy(parked)
                forged["past"][0][field] = changed
                try:
                    mesh.scoped_strategy(*args, resume=forged)
                except ValueError as error:
                    if "strategy" not in str(error):
                        raise
                else:
                    raise AssertionError(f"accepted a changed strategy {field}")
            result = mesh.scoped_strategy(*args, resume=parked)
            assert result["status"] == "complete" and result["remaining"] == []
            assert len(result["bank"]["origins"]) == 1 and result["bank"]["fresh"] == [53]
            cut.update(complete=result["archive"], run=result["id"], bank=result["bank"])
    assert cuts[0]["bank"]["origins"] != cuts[1]["bank"]["origins"]
    return cuts


def settle(directory, cuts):
    desks = members(directory)
    payments = []
    with Mesh({w: desks[w] for w in (MID, DONOR)}) as mesh:
        for cut in cuts:
            token = mesh.send_scoped_strategy(MID, cut["branch"], cut["ticket"], WEST_FACT,
                                              cut["source"], resume=cut["complete"])
            assert token["remote"]
            cut["slot"] = token["slot"]
            paid = mesh.receive_scoped_transport(token)
            assert paid["status"] == "ground-admitted" and paid["origins"] == cut["bank"]["origins"]
            assert paid["reused"] == [41] and paid["requested"] == [53]
            payments.append(paid)
    with closing(sqlite3.connect(f"file:{directory / f'{DONOR}.sqlite'}?mode=ro", uri=True)) as db:
        for cut, paid in zip(cuts, payments, strict=True):
            # Each branch made exactly one purchase. Read the question which
            # the donor actually signed from its own journal.
            (raw,), = db.execute("SELECT reply FROM witness_answers WHERE caller=? AND branch=?",
                                 (str(MID), str(cut["branch"]))).fetchall()
            answer = json_words.loads(raw)
            assert answer["question"]["claim"]["cases"] == [ADDED] and answer["witness"] == WEST_FACT[-1]
            assert answer["proof"]["event_sha256"] in {node["event_sha256"] for node in paid["proof"]["nodes"]}
    with closing(sqlite3.connect(f"file:{directory / f'{MID}.sqlite'}?mode=ro", uri=True)) as db:
        for cut in cuts:
            runs = db.execute("SELECT run FROM scoped_strategy_issues WHERE branch=? AND slot=?",
                              (str(cut["branch"]), cut["slot"])).fetchall()
            assert runs == [(cut["run"],)]
    return payments


def run(directory):
    historical = prepare(directory)
    path = save_suspensions(directory)
    cuts = resume_suspensions(directory, path)
    flights = continue_onward(directory, historical, settle(directory, cuts))
    assert [f["reading"] for f in flights] == [89, 91]
    return [{"strategy": cut["source"]["order"], "strategy_run": cut["run"], "saved_read": cut["archive"]["past"][0],
             "resumed_read": cut["complete"]["past"][1], "historical_proof": event, **flight}
            for cut, event, flight in zip(cuts, historical, flights, strict=True)]


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
