"""Compare a paid conjunction with a scoped deduction of its two observations.

Run python3 examples/conditional_section_history.py to build the section,
pay its old observation, and transport that history into two new clocks.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.authored_resident import _perform as call, _var as var
from calculus.section_reopen import declaration
from examples import clock_section, common_route_repair, presented_clock_port
from examples import refoliate_observations, reopen_selected_proof, shared_observation_strategy
from examples.generative_vats import open_scope, policy, rejected, set_cut
from examples.scoped_itinerary import DONOR, MID, members
from runtime import json_words, section_strategy
from runtime.mesh import Mesh


AMBIENT_ROOT, EMPTY_ROOT, AMBIENT_QUERY = 702, 703, 708
SPONSOR, CONDITIONAL_ROOT, EMPTY_ATTEMPT, DISPATCH = 719, 720, 721, 722
DEDUCED = ("Pair", "Bool", "Bool")


def exercise(directory):
    """Extend the four-vat journals produced by refoliate_observations.exercise."""
    desks = members(directory)
    with Mesh({world: desks[world] for world in (MID, DONOR)}) as mesh:
        def rpc(op, **args):
            return mesh.invoke(MID, {"op": op, **args})

        def quote(root, previous, owner):
            return rpc("admit-section-history", root=root, previous=previous, sponsor=owner["ticket"])

        def stage(branch, key, query):
            guard = {"history": 651, "level": 0, "group": 0, "key": key,
                     "query": query, "quantifier": "all", "cite": []}
            rpc("start", branch=branch, program=[{"stage": guard}, {"regraft": {}}])
            rpc("grant", branch=branch, key=key)
            assert mesh.advance(MID, branch)["op"] == "stage"

        before = rpc("root-info", root=AMBIENT_ROOT)
        empty = rpc("root-info", root=EMPTY_ROOT)
        grant = [section_strategy.HISTORY_GRANT, before["stamp"], CONDITIONAL_ROOT]
        empty_grant = [section_strategy.HISTORY_GRANT, empty["stamp"], EMPTY_ATTEMPT]
        owner = open_scope(mesh, MID, SPONSOR, policy())
        missing = rejected("grant", lambda: quote(CONDITIONAL_ROOT, AMBIENT_ROOT, owner))
        # Same previous stamp but permission for another publication does not pay.
        wrong = [section_strategy.HISTORY_GRANT, before["stamp"], EMPTY_ATTEMPT]
        owner = set_cut(mesh, MID, SPONSOR, owner, policy(), policy(wrong))
        wrong_pin = rejected("grant", lambda: quote(CONDITIONAL_ROOT, AMBIENT_ROOT, owner))
        assert rpc("root-info", root=CONDITIONAL_ROOT) is None
        permits = policy(grant, empty_grant)
        owner = set_cut(mesh, MID, SPONSOR, owner, policy(), permits)
        impossible = rejected("no compatible receiving world", lambda: quote(EMPTY_ATTEMPT, EMPTY_ROOT, owner))
        assert rpc("root-info", root=EMPTY_ATTEMPT) is None

        conditional = quote(CONDITIONAL_ROOT, AMBIENT_ROOT, owner)
        assert conditional["sponsorship"]["ticket"] == owner["ticket"] and conditional["owner"] == before["owner"]
        assert before["plan"]["depth"] == 2 and before["domain"]["compatible_worlds"] == 1
        assert conditional["domain"]["fixed"] == [[23, True], [29, True]]
        assert conditional["plan"]["depth"] == 0 and conditional["plan"]["uniform"] == [1]
        assert conditional["stamp"] != before["stamp"]
        signatures = {"deduced": ("Nat", DEDUCED)}
        read = declaration("read", "atom", "Nat", signatures, DEDUCED,
                           call("deduced", var("atom"), "result", {"return": var("result")}))
        source = {"leaves": signatures, "programs": [read]}
        cut = [{"query": "deduced", "section_strategy": {
            "world": MID, "root": CONDITIONAL_ROOT, "method": "deduced"}}]
        deductions = []
        for branch, atom in ((723, 23), (724, 29)):
            answer = rpc("start-environment-query", branch=branch, source=source,
                         query="read", argument=atom, cut=cut)
            assert answer["value"] == [True, True] and answer["reads"] == [["deduced", atom]]
            deductions.append([atom, answer["value"]])

        ambient = rpc("inspect-environment-query", branch=AMBIENT_QUERY)
        assert [arg[1] for name, arg in ambient["reads"] if name == "inspect"] == [23, 29]
        waiting = rpc("start-section-strategy", root=CONDITIONAL_ROOT, branch=DISPATCH,
                      donor={"world": DONOR, "root": 691}, query="dispatch")
        assert waiting["pending"][-1][0] == "choose" and not any(n == "inspect" for n, _ in waiting["reads"])
        for writer, target, query in ((725, 731, DISPATCH), (726, 732, DISPATCH), (727, 733, AMBIENT_QUERY)):
            stage(writer, target, query)
        assert mesh.advance(MID, 725)["op"] == "await-query"
        paid = mesh.receive_environment_witness(mesh.send_environment_witness(MID, DISPATCH, waiting["ticket"]))
        assert paid["value"] == ambient["value"] == [True, 630]
        assert [n for n, _ in paid["reads"]] == ["choose", "resolve", "step"]
        assert paid["proof"] != ambient["proof"]
        first = mesh.advance(MID, 725)["target"]
        assert first["value"] == 630 and first["query"]["proof"] == paid["proof"]

        # Recut only the sponsor. Both protected keys retain their write grants.
        set_cut(mesh, MID, SPONSOR, owner, policy(), policy(empty_grant))
        failure = mesh.advance(MID, 726)
        assert failure["reason"] == "query-revoked" and rpc("target", key=732) is None
        assert rpc("target", key=731) == first
        old = mesh.advance(MID, 727)["target"]
        assert old["value"] == 630 and old["query"]["proof"] == ambient["proof"]

    return {"physical_worlds": before["domain"]["total_worlds"],
            "compatible_worlds": before["domain"]["compatible_worlds"], "deductions": deductions,
            "observation_depths": {"ambient": before["plan"]["depth"], "sponsored": conditional["plan"]["depth"]},
            "uniform_ranks": conditional["plan"]["uniform"], "rank_donor": [DONOR, 691],
            "first_hop": old["value"], "ambient_and_sponsored_proofs_differ": paid["proof"] != ambient["proof"],
            "admission_refusals": {"missing": missing, "other_publication": wrong_pin, "empty_region": impossible},
            "writes": {"before_revocation": first["value"], "after_revocation": failure["reason"],
                       "ambient_after_revocation": old["value"]}}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        presented_clock_port.exercise(path, presented_clock_port.fund(path))
        clock_section.exercise(path)
        reopen_selected_proof.exercise(path)
        common_route_repair.exercise(path)
        shared_observation_strategy.exercise(path)
        refoliate_observations.exercise(path)
        print(json_words.dumps(exercise(path), indent=2))
