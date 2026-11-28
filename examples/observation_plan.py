"""Compare a section resident's actual query receipts with a certified observation plan.

Run python3 examples/observation_plan.py. The receiving vat supplies ordinary,
immutable typed table observations for inspect, choose and resolve. The two
native workers independently execute the query source and check the plan.
"""
from itertools import count
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.section_strategy import source
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.observation_plan_lower import lower_evidence
from runtime.observation_plan_native import verify
from runtime.observation_strategy import synthesize, synthesize_partial
from runtime.operation_program import encode_value
from runtime.vat import Refused


def resident(rpc, roots, branch, stamp, code, nodes, atoms, mask, *, fork_branch=None):
    """Run the compiled source without consulting the checker's predicted path."""
    def pin(name, argument, value):
        arg_type, result_type = code["leaves"][name]
        root = next(roots)
        entry = [0, encode_value(arg_type, argument), encode_value(result_type, value)]
        rpc("publish", root=root, entries=[entry])
        return [name, argument, root, 0]

    cut = [pin("inspect", [stamp, key], (mask >> k) & 1) for k, key in enumerate(atoms)]
    choices = []
    for leaf, node in enumerate(nodes):
        if "ranks" not in node:
            continue
        ranks = node["ranks"]
        if ranks:
            # The donor can make different lawful choices at the very same leaf.
            chosen = ranks[mask.bit_count() % len(ranks)]
            choices.append(pin("choose", [stamp, leaf], chosen))
            for rank in ranks:
                cut.append(pin("resolve", [stamp, [leaf, rank]], [True, [rank, rank + 1000]]))
        else:
            cut.append(pin("resolve", [stamp, [leaf, 0]], [False, [0, 0]]))

    first = rpc("start-environment-query", branch=branch, source=code, query="select", argument=stamp, cut=cut)
    withheld = first["status"] == "pending"
    suspended = None
    if fork_branch is not None:
        assert withheld
        suspended = rpc("seal-environment-query", branch=branch, root=next(roots), ticket=first["ticket"])
    if withheld:
        assert first["pending"][-1] == first["reads"][-1] and first["reads"][-1][0] == "choose"
        assert first["proof"] is None and first["value"] is None
        assert all(name == "inspect" for name, _ in first["reads"][:-1])
        result = rpc("renew-environment-query", branch=branch, ticket=first["ticket"], cut=cut + choices)
    else:
        result = first
    assert result["status"] == "done" and result["proof"] is not None

    seal = rpc("seal-environment-query", branch=branch, root=next(roots), ticket=result["ticket"])
    paid = {(n["name"], tuple(n["input"])): n for n in seal["archive"]["nodes"]
            if n["name"] in ("inspect", "choose")}
    reads = []
    for name, argument in result["reads"]:
        if name == "inspect":
            premise = paid[name, tuple(argument)]
            assert argument[0] == stamp and premise["value"] in (0, 1) and premise["origin"]
            reads.append([argument[1], bool(premise["value"])])
    method, (resolved_stamp, (leaf, rank)) = result["reads"][-1]
    assert method == "resolve" and resolved_stamp == stamp
    names = [name for name, _ in result["reads"]]
    suffix = names[len(reads):]
    assert names[:len(reads)] == ["inspect"] * len(reads)
    if withheld:
        assert suffix == ["choose", "resolve"] and result["reads"][:-1] == first["reads"]
        assert result["reads"][-2] == ["choose", [stamp, leaf]]
        assert paid["choose", (stamp, leaf)]["value"] == rank
        assert result["value"] == [True, [rank, rank + 1000]]
    else:
        assert suffix == ["resolve"] and rank == 0 and result["value"] == [False, [0, 0]]
    observed = {"reads": reads, "leaf": leaf, "rank": rank if withheld else None, "awaited_choice": withheld}
    if suspended is not None:
        alternate = next(r for r in nodes[leaf]["ranks"] if r != rank)
        another_choice = pin("choose", [stamp, leaf], alternate)
        fork = rpc("start-environment-query", branch=fork_branch, source=code, query="select", argument=stamp,
                   cut=cut + [another_choice], archive=suspended["archive"])
        assert fork["reads"] == first["reads"] + [["resolve", [stamp, [leaf, alternate]]]]
        assert fork["status"] == "done" and fork["value"] == [True, [alternate, alternate + 1000]]
        assert fork["proof"] != result["proof"]
        observed["fork_rank"] = alternate
    return observed


def compare(rpc, roots, branches, stamp, atoms, rows, plan, *, fork_world=None):
    code = source(plan["nodes"], plan["root"])
    present = [mask for mask, row in enumerate(rows) if row is not None]
    lower = lower_evidence(len(atoms), [row or [] for row in rows], present, plan["depth"])
    report = verify(atoms, rows, plan, lower=lower)
    assert report["optimal"] and [row[0] for row in report["runs"]] == present
    observations = {}
    for mask, leaf, depth in report["runs"]:
        checked = verify(atoms, rows, plan, world=mask)["trace"]
        actual = resident(rpc, roots, next(branches), stamp, code, plan["nodes"], atoms, mask,
                          fork_branch=next(branches) if mask == fork_world else None)
        assert checked == {"world": mask, "leaf": actual["leaf"], "reads": actual["reads"]}
        assert (leaf, depth) == (actual["leaf"], len(actual["reads"]))
        if rows[mask]:
            assert actual["rank"] in rows[mask] and actual["rank"] in plan["nodes"][leaf]["ranks"]
            if mask == fork_world:
                assert actual["fork_rank"] in rows[mask]
        else:
            assert actual["rank"] is None and plan["nodes"][leaf]["ranks"] == []
        observations[mask] = actual
    assert report["depth"] == max(len(row["reads"]) for row in observations.values())
    return observations


def run(directory):
    world = 17
    roots, branches = count(100), count(1)
    with Mesh({world: local_member(world, directory / "observations.sqlite")}) as mesh:
        def rpc(op, **args):
            return mesh.invoke(world, {"op": op, **args})

        # Bit 99 selects which physical question the payer needs. Both forks
        # share the positive terminal as well as the stamped refusal terminal.
        atoms = [14, 20, 99]
        rows = [[5, 11] if mask & (2 if mask & 4 else 1) else [] for mask in range(8)]
        plan = synthesize(atoms, rows)
        full = compare(rpc, roots, branches, 41, atoms, rows, plan, fork_world=1)
        assert plan["depth"] == 2
        assert all([key for key, _ in row["reads"]] == [99, 20 if mask & 4 else 14]
                   for mask, row in full.items())
        assert len({row["leaf"] for row in full.values()}) == 2
        assert {row["rank"] for row in full.values()} == {5, 11, None}
        assert (full[1]["rank"], full[1]["fork_rank"]) == (11, 5)

        # Paid history fixes atom 7 to true. Mask 3 is an admitted refusal;
        # mask 0 can follow the raw DAG, but has no admissible trace.
        atoms = [7, 9]
        rows = [None, [11], None, []]
        plan = synthesize_partial(atoms, rows)
        partial = compare(rpc, roots, branches, 73, atoms, rows, plan)
        assert partial[1]["reads"] == [[9, False]] and partial[3]["reads"] == [[9, True]]
        assert partial[1]["rank"] == 11 and partial[3]["rank"] is None
        outside = resident(rpc, roots, next(branches), 73, source(plan["nodes"], plan["root"]),
                           plan["nodes"], atoms, 0)
        assert outside == partial[1]
        for excluded in (0, 2):
            try:
                verify(atoms, rows, plan, world=excluded)
            except Refused as error:
                assert "requested valuation" in str(error)
            else:
                raise AssertionError(f"certified an excluded valuation {excluded}")
    return {"adaptive": full, "partial": partial, "excluded_masks": [0, 2]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
