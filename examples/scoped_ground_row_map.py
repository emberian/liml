"""Carry one Ground proof through a growing survey return with its donor offline."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from candle import common, rowmap
from examples.scoped_family import FAMILY, WEST_FACT, policy, step, survey_return
from runtime import json_words, scoped_map_audit
from runtime.mesh import Mesh, local_member


def run(directory):
    home, receiver, donor, onward = 71, 72, 73, 74
    root, catalogue = 61, 12
    mapped_branch, uncovered_branch = 3, 4
    witness = WEST_FACT[-1]
    old_cases = [[41, [7, witness]]]
    new_cases = [[41, [witness, 7, 89]], [53, [1, witness, 7]]]
    smaller_cases = [new_cases[0], [53, [1, witness]]]
    edition = [*FAMILY[:2], 1, [*FAMILY[3], [53, *FAMILY[3][0][1:]]]]
    replay = policy(WEST_FACT)

    def rule(cases, row_maps=None):
        proof_rule = {"ground": WEST_FACT[:2], "provider": {"world": donor, "root": catalogue}, "cases": cases}
        if row_maps is not None:
            proof_rule["row_maps"] = row_maps
        return dict(policy(), proof_rules=[proof_rule])

    worker = str(native_worker())
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (home, receiver, donor, onward)}
    for member in members.values():
        member["argv"].extend(["--kernel", worker])

    with Mesh(members) as mesh:
        mesh.invoke(donor, {"op": "publish-witnesses", "root": catalogue, "candidates": [witness]})
        parked = survey_return(mesh, home, 1, 0, rule(old_cases))
        assert parked["status"] == "family-wait" and parked["event"]["missing"] == [WEST_FACT]
        token = mesh.send_scoped_ground(home, 1, parked["ticket"], WEST_FACT)
        original = mesh.receive_scoped_ground(token)
        assert original["claim"]["cases"] == old_cases
        event = original["event_sha256"]

        def from_original(target, positions):
            return {"target": target, "origin": event, "source": 41, "positions": positions}

        # positions[i] names the destination occurrence of old alternative i.
        maps = [from_original(41, [1, 0]), from_original(53, [2, 1])]
        partial = [maps[0], from_original(53, [0, 1])]
        good = mesh.carry_scoped(home, 1, root, receiver, mapped_branch,
                                 replay_policy=replay, live_policy=rule(new_cases, maps))
        short = mesh.carry_scoped(home, 1, root, receiver, uncovered_branch,
                                  replay_policy=replay, live_policy=rule(smaller_cases, partial))
        assert good["ticket"]["image"] == short["ticket"]["image"]

    # Inspect both cuts with only the custodian's database and kernels available.
    local = {receiver: members[receiver]}
    with Mesh(local) as mesh:
        first = step(mesh, receiver, mapped_branch, good, edition=edition)
        second = step(mesh, receiver, uncovered_branch, short, edition=edition)
        claims = [[41, *WEST_FACT], [53, *WEST_FACT]]
        for waiting in (first, second):
            assert waiting["event"]["claims"] == claims
            assert waiting["event"]["missing"] == [WEST_FACT]
            assert waiting["event"]["row"] == parked["event"]["row"]
        token = mesh.send_scoped_transport(receiver, mapped_branch, first["ticket"], WEST_FACT)
        assert not token["remote"]

        # Both proposed rows still contain witness 88. The shorter row drops
        # alternative 7, so its old conditional proof cannot be transported.
        try:
            mesh.send_scoped_transport(receiver, uncovered_branch, second["ticket"], WEST_FACT)
        except ValueError as exc:
            if "world has no configured member" not in str(exc):
                raise
        else:
            raise AssertionError("uncovered case 53 should require the absent donor")
        short_state = mesh.invoke(receiver, {"op": "inspect", "branch": uncovered_branch})
        issued = [e for e in short_state["events"] if e["op"] == "prepare-scoped-transport"]
        question = issued[-1]["question"]
        assert question["claim"]["cases"] == [smaller_cases[1]]
        publication = {"op": "publish-scoped-map-audit", "branch": uncovered_branch,
                       "root": 92, "ticket": second["ticket"], "fact": WEST_FACT, "label": 53}
        audit = mesh.invoke(receiver, publication)
        assert audit["status"] == "no-total-map" and audit["alternative"] == 7
        assert audit["witness_listed"] and audit["source_position"] == 0
        assert mesh.invoke(receiver, publication) == audit
        assert mesh.invoke(receiver, {"op": "reopen-scoped", "branch": uncovered_branch}) == second

    with Mesh(local) as mesh:
        settled = mesh.receive_scoped_transport(token)
        assert (settled["reused"], settled["requested"]) == ([41, 53], [])
        assert settled["claim"]["cases"] == new_cases
        assert settled["claim"]["scope"] != original["claim"]["scope"]
        proof = settled["proof"]
        assert proof["profile"] == rowmap.PROFILE
        assert proof["nodes"][-1]["from"] == [[0, 0, [1, 0]], [0, 0, [2, 1]]]
        assert proof["nodes"][0]["event_sha256"] == event

    # Publish the mapped proof while its parked return can still be re-opened.
    with Mesh({w: members[w] for w in (receiver, onward)}) as mesh:
        moved = mesh.carry_scoped(receiver, mapped_branch, 62, onward, 5, replay_policy=replay,
                                  live_policy=rule(new_cases))
        seal = mesh.invoke(receiver, {"op": "root-info", "root": 62})["archive"]
        origins = {row["proof"]["event_sha256"]: row for row in seal["ground_origins"]}
        assert origins[event]["source"] == {"world": home, "branch": 1, "root": root}
        assert origins[settled["event_sha256"]]["source"] == moved["ticket"]["origin"]
        assert origins[settled["event_sha256"]]["rule"]["row_maps"] == maps

    def finish(mesh, world, branch, funded):
        answer = step(mesh, world, branch, funded)
        assert answer["event"]["row"] == parked["event"]["row"]
        assert answer["event"]["proof"]["claims"] == claims
        callback = step(mesh, world, branch, answer)
        assert callback["status"] == "asked" and callback["event"]["question"][-1] == witness
        measured = step(mesh, world, branch, callback)
        done = step(mesh, world, branch, measured)
        assert done["status"] == "done" and done["event"]["value"] == witness + 1
        return done["event"]

    with Mesh(local) as mesh:
        checked = common.verify(**settled["claim"], witness=witness, certificate=proof)
        assert checked == settled["event_sha256"]
        assert mesh.receive_scoped_transport(token) == dict(settled, duplicate=True)
        reopened = mesh.invoke(receiver, {"op": "reopen-scoped", "branch": mapped_branch})
        assert reopened["ticket"] == settled["ticket"]
        result = finish(mesh, receiver, mapped_branch, reopened)

    # Vat 74 has neither a proof donor nor a new row map. Its tables now
    # agree exactly with the conclusion proved by 72 from the older tables.
    with Mesh({onward: members[onward]}) as mesh:
        cold = mesh.invoke(onward, {"op": "reopen-scoped", "branch": 5})
        assert cold == moved
        request = mesh.send_scoped_transport(onward, 5, cold["ticket"], WEST_FACT)
        assert not request["remote"]
        again = mesh.receive_scoped_transport(request)
        assert (again["reused"], again["requested"]) == ([41, 53], [])
        assert again["claim"]["cases"] == new_cases
        assert again["claim"]["scope"] != settled["claim"]["scope"]
        assert again["event_sha256"] != settled["event_sha256"]
        assert finish(mesh, onward, 5, again) == result

    # The obstruction to transporting *every* choice survives a successful
    # fresh proof about this one witness. Read both judgments at the same owner.
    with Mesh({w: members[w] for w in (receiver, donor)}) as mesh:
        request = mesh.send_scoped_transport(receiver, uncovered_branch, second["ticket"], WEST_FACT)
        recovered = mesh.receive_scoped_transport(request)
        assert (recovered["reused"], recovered["requested"]) == ([41], [53])
        assert finish(mesh, receiver, uncovered_branch, recovered) == result
        historical = mesh.invoke(receiver, {"op": "root-info", "root": 92})
        assert historical == audit
        refutation = scoped_map_audit.verify_obstruction(historical)

    return {"old_cases": old_cases, "new_cases": new_cases, "destination_maps": maps,
            "proof_profile": rowmap.PROFILE, "receiving_event": checked,
            "reused": settled["reused"], "requested": settled["requested"],
            "unavailable_donor_cases": question["claim"]["cases"],
            "onward_event": again["event_sha256"], "onward_reused": again["reused"],
            "counterexample": {"old_alternative": audit["alternative"], "receiving_case": 53,
                               "candle_obstruction": refutation, "fresh_witness_event": recovered["event_sha256"]},
            "callback_value": result["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
