"""Quantify a correlated survey and revise a resident decision from partial evidence.

Run with python3 examples/joint_predicate_query.py on a configured Candle host.
Each bit individually has both readings at both cuts. The conjunction of the
two readings at the same surveyed location is observable by a resident.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.fiber_quantifier import declarations, partial_declarations
from examples.scoped_itinerary import MID, members
from examples.scoped_observation import prepare
from examples.scoped_observation_join import assemble, import_second, parents
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram, encode_value


READING = ("Pair", "Nat", "Nat")
STATUS = ("Pair", "Bool", "Bool")


def source():
    arg = {"param": "reading"}
    equal = OperationProgram.compile({"reading": READING}, {}, "Bool",
                                     {"return": {"eq": [{"fst": arg}, {"snd": arg}]}})
    views = {n: ("Nat", ("Pair", "Bool", READING)) for n in ("before", "after", "added", "lost")}
    programs = [["agree", equal.source()]]
    programs += declarations("agree-everywhere", "all", "agree", reading=READING)
    programs += partial_declarations("all-permitted", "all", "permit-status", reading=READING)
    programs += partial_declarations("some-permitted", "some", "permit-status", reading=READING)
    return {"leaves": dict(views, **{"permit-status": (READING, STATUS)}), "programs": programs}


def cut(joined, bank=None):
    methods = [{"query": name, "observation": {"publication": joined["observation"],
                                                "seal": joined["seal"], "component": name}}
               for name in ("before", "after", "added", "lost")]
    if bank is not None:
        methods.append({"query": "permit-status", "knowledge": {"root": bank, "method": 3}})
    return methods


def decisions(directory, joined):
    desk = {MID: members(directory)[MID]}
    def start(mesh, branch, name, bank=None):
        return mesh.invoke(MID, {"op": "start-environment-query", "branch": branch, "stage": 8,
                                 "query": name, "argument": 0, "source": source(), "cut": cut(joined, bank)})

    def renew(mesh, head, bank):
        ticket = head["ticket"]
        return mesh.invoke(MID, {"op": "renew-environment-query", "branch": ticket["branch"],
                                 "ticket": ticket, "cut": cut(joined, bank)})

    # Opposite conclusions about the same physical location are published
    # at distinct, immutable roots. The cut chooses one at a time.
    address = encode_value(READING, (1, 0))
    with Mesh(desk) as mesh:
        logical = start(mesh, 201, "agree-everywhere")
        assert logical["value"] is False and ["added", 0] in logical["reads"]
        assert ["after", 0] not in logical["reads"]
        for root, entries in ((201, [[3, address, 0]]), (202, [[3, address, 1]]), (203, [])):
            mesh.invoke(MID, {"op": "publish", "root": root, "entries": entries})
        universal = start(mesh, 202, "all-permitted", 201)
        existential = start(mesh, 203, "some-permitted", 201)
        reads = [arg for key, arg in universal["reads"] if key == "permit-status"]
        assert reads == [[0, 1], [1, 0]]
        assert universal["value"] == [True, False] and existential["value"] == [False, False]
    with Mesh(desk) as mesh:
        now_some = renew(mesh, existential, 202)
        no_entries = renew(mesh, universal, 203)
        assert now_some["value"] == [True, True] and no_entries["value"] == [False, False]
        withheld = renew(mesh, no_entries, None)
        assert withheld["status"] == "pending" and withheld["pending"][-1] == ["permit-status", [0, 1]]
    return {"coordinate_agreement_after": logical["value"], "surveyed_pairs": reads,
            "all_with_late_counterexample": universal["value"], "some_with_only_counterexample": existential["value"],
            "some_after_renewal": now_some["value"], "empty_bank": no_entries["value"],
            "withdrawn_method": withheld["pending"][-1]}


def run(directory):
    arrived = prepare(directory)
    axes = parents(directory, arrived)
    joined = assemble(directory, arrived["ticket"], axes)
    import_second(directory, joined, axes[1])
    return decisions(directory, joined)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
