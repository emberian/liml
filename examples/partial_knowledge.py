"""Decide boarding from a dispatcher's posted station/platform ledger.

Run with python3 examples/partial_knowledge.py. The first bit records whether
the dispatcher has an entry. The second records whether boarding is open.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram, encode_value


STATION_PLATFORM = ["Pair", "Nat", "Nat"]
POSTING = ["Pair", "Bool", "Bool"]
WEST, EAST = 81, 83
OPEN, CLOSED, LATE = (12, 3), (12, 4), (12, 5)
METHOD = 7


def source():
    leaves = {"posting": [STATION_PLATFORM, POSTING]}
    posted = var("posted")
    board = call("posting", var("platform"), "posted",
                 {"return": {"if": [{"fst": posted}, {"snd": posted}, False]}})
    program = OperationProgram.compile({"platform": STATION_PLATFORM}, leaves, "Bool", board)
    return {"leaves": leaves, "programs": [["may-board", program.source()]]}


def publish(mesh, world, root, entries):
    rows = [[METHOD, encode_value(STATION_PLATFORM, key), bit] for key, bit in entries]
    mesh.invoke(world, {"op": "publish", "root": root, "entries": rows})
    return [{"query": "posting", "knowledge": {"root": root, "method": METHOD}}]


def start(mesh, world, branch, query, platform, cut, **extra):
    return mesh.invoke(world, {"op": "start-environment-query", "branch": branch, "source": source(),
                               "query": query, "argument": list(platform), "cut": cut, **extra})


def renew(mesh, world, head, cut):
    return mesh.invoke(world, {"op": "renew-environment-query", "branch": head["ticket"]["branch"],
                               "ticket": head["ticket"], "cut": cut})


def posting_evidence(mesh, world, decision):
    ticket = decision["ticket"]

    def resolve(reference):
        return mesh.invoke(world, {"op": "resolve-environment-query", "branch": ticket["branch"],
                                   "ticket": ticket, "reference": reference})

    consumer = resolve(decision["proof"])
    premise, = consumer["premises"]
    proof = resolve(premise)
    posting = resolve(proof["conclusion"])
    assert consumer["conclusion"] == decision["statement"] and posting["query"] == "posting"
    assert posting["argument"] == list(LATE) and not proof["premises"]
    return {"value": posting["value"], "origin": proof["origin"], "statement": proof["conclusion"], "proof": premise}


def run(directory):
    desks = {w: local_member(w, directory / f"{w}.sqlite") for w in (WEST, EAST)}
    worker = str(native_worker())
    for member in desks.values():
        member["argv"].extend(["--kernel", worker])

    with Mesh({WEST: desks[WEST]}) as mesh:
        bulletin = [(OPEN, 1), (CLOSED, 0)]
        first = publish(mesh, WEST, 40, bulletin)
        survey = [start(mesh, WEST, i, "posting", key, first) for i, key in enumerate((OPEN, CLOSED, LATE), 1)]
        assert all(h["status"] == "done" and h["proof"] is not None for h in survey)
        posted = [h["value"] for h in survey]
        assert posted == [[True, True], [True, False], [False, False]]

        unlisted = start(mesh, WEST, 4, "may-board", LATE, first)
        unknown = posting_evidence(mesh, WEST, unlisted)
        bulletin.append((LATE, 0))
        closed = renew(mesh, WEST, unlisted, publish(mesh, WEST, 41, bulletin))
        denial = posting_evidence(mesh, WEST, closed)
        reissued = renew(mesh, WEST, closed, publish(mesh, WEST, 42, bulletin))
        replacement = posting_evidence(mesh, WEST, reissued)
        assert all(h["status"] == "done" and h["value"] is False for h in (unlisted, closed, reissued))
        assert unlisted["statement"] == closed["statement"] == reissued["statement"]
        assert len({h["proof"] for h in (unlisted, closed, reissued)}) == 3
        assert unknown["value"] == [False, False] and denial["value"] == replacement["value"] == [True, False]
        assert unknown["statement"] != denial["statement"] == replacement["statement"]
        assert denial["proof"] != replacement["proof"] and denial["origin"] != replacement["origin"]
        seal = mesh.invoke(WEST, {"op": "seal-environment-query", "branch": 4,
                                  "ticket": reissued["ticket"], "root": 43})

    with Mesh({EAST: desks[EAST]}) as mesh:
        # EAST has an opening posted under the very same numerical root.
        # Its query branch first receives only the historical decision.
        local_cut = publish(mesh, EAST, 42, [(LATE, 1)])
        waiting = start(mesh, EAST, 5, "may-board", LATE, [], archive=seal["archive"])
        assert waiting["status"] == "pending" and waiting["pending"][-1] == ["posting", list(LATE)]
        assert waiting["value"] is None and waiting["statement"] is None and waiting["proof"] is None

    with Mesh({EAST: desks[EAST]}) as mesh:
        cold = mesh.invoke(EAST, {"op": "inspect-environment-query", "branch": 5})
        assert cold["ticket"] == waiting["ticket"]
        board = renew(mesh, EAST, cold, local_cut)
        opening = posting_evidence(mesh, EAST, board)
        assert board["status"] == "done" and board["value"] is True and opening["value"] == [True, True]
        evidence = (unknown, denial, replacement, opening)
        origins = [h["origin"] for h in evidence]
        assert [o[1:4] for o in origins] == [[WEST, 40, METHOD], [WEST, 41, METHOD],
                                               [WEST, 42, METHOD], [EAST, 42, METHOD]]
        assert all(o[6] == encode_value(STATION_PLATFORM, LATE) for o in origins)
        assert [o[-1] for o in origins] == [0, 1, 1, 2]
        assert denial["origin"][5] == replacement["origin"][5]  # Identical table contents at two roots.

    return {"platform": list(LATE), "postings": posted,
            "west_boarding": [h["value"] for h in (unlisted, closed, reissued)],
            "west_statement": f"{closed['statement']:064x}",
            "west_proofs": [f"{h['proof']:064x}" for h in (unlisted, closed, reissued)],
            "bulletins": [{"world": o[1], "root": o[2], "posting": h["value"]} for o, h in zip(origins, evidence)],
            "east_wait": waiting["pending"][-1], "east_boarding": board["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
