"""A receiver obtains two current-cut Candle proofs while the author is offline."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_family import EXTRA_FACT, GROWN, WEST_FACT, policy, set_cut, step, survey_return
from runtime import json_words
from runtime.mesh import Mesh, local_member


def run(directory):
    author, owner, donor = 71, 72, 73
    branch, child, catalog = 1, 3, 12
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (author, owner, donor)}
    worker = str(native_worker())
    for m in members.values():
        m["argv"].extend(["--kernel", worker])
    replay = policy(WEST_FACT, EXTRA_FACT)
    # Case 53 is a second, independently constrained use of the same evidence.
    edition = [*GROWN[:3], [*GROWN[3], [53, *GROWN[3][1][1:]], [63, *GROWN[3][0][1:]]]]
    provider = {"world": donor, "root": catalog}
    live = dict(policy(), proof_rules=[
        {"ground": WEST_FACT[:2], "provider": provider, "cases": [[41, [88]], [63, [7, 88]]]},
        {"ground": EXTRA_FACT[:2], "provider": provider, "cases": [[52, [1, 89]], [53, [89, 9]]]},
    ])
    with Mesh({w: members[w] for w in (author, owner)}) as mesh:
        initial = survey_return(mesh, author, branch, 0, policy())
        assert initial["event"]["missing"] == [WEST_FACT]
        carried = mesh.carry_scoped(author, branch, 61, owner, child, replay_policy=replay, live_policy=live)

    with Mesh({w: members[w] for w in (owner, donor)}) as mesh:
        mesh.invoke(donor, {"op": "publish-witnesses", "root": catalog, "candidates": [88, 89]})
        old_ticket = mesh.send_scoped_ground(owner, child, carried["ticket"], WEST_FACT)
        old = mesh.receive_scoped_ground(old_ticket)
        assert old["claim"]["cases"] == [[41, [88]]]
        # Reusing the same triple for a new case still requires current adjudication.
        grew = step(mesh, owner, child, old, edition=edition)
        assert grew["event"]["missing"] == [WEST_FACT, EXTRA_FACT]
        # An authority edit can happen between issuance and delivery.
        obsolete = mesh.send_scoped_ground(owner, child, grew["ticket"], WEST_FACT)
        held = set_cut(mesh, owner, child, grew, replay, policy())
        try:
            mesh.receive_scoped_ground(obsolete)
        except (RuntimeError, ValueError) as error:
            assert "authority changed" in str(error), str(error)
        else:
            raise AssertionError("a withdrawn proof rule admitted an outstanding certificate")
        current = set_cut(mesh, owner, child, held, replay, live)
        questions = [mesh.send_scoped_ground(owner, child, current["ticket"], fact)
                     for fact in grew["event"]["missing"]]

    # Both replies survived the router restart. They address one image and epoch.
    with Mesh({w: members[w] for w in (owner, donor)}) as mesh:
        extra = mesh.receive_scoped_ground(questions[1])
        west = mesh.receive_scoped_ground(questions[0])
        assert [extra["status"], west["status"]] == ["ground-admitted"] * 2
        assert extra["claim"]["cases"] == [[52, [1, 89]], [53, [89, 9]]]
        assert west["claim"]["cases"] == [[41, [88]], [63, [7, 88]]]
        repeated = mesh.receive_scoped_ground(questions[0])
        assert repeated == dict(west, duplicate=True)
    with Mesh({owner: members[owner]}) as mesh:
        receipt = step(mesh, owner, child, west)
        assert receipt["status"] == "answered"
        assert receipt["event"]["proof"]["claims"] == [[41, *WEST_FACT], [52, *EXTRA_FACT], [53, *EXTRA_FACT], [63, *WEST_FACT]]
        called = step(mesh, owner, child, receipt)
        answered = step(mesh, owner, child, called)
        done = step(mesh, owner, child, answered)
        assert called["status"] == "asked" and done["status"] == "done"
        assert done["event"]["value"] == 89
        state = mesh.invoke(owner, {"op": "inspect", "branch": child})
        assert not state.get("ground_payments") and not state["live_policy"]["grounds"]
    return {"origin": carried["ticket"]["origin"], "outer_reply": receipt["event"]["row"],
            "prior_paid_cases": old["claim"]["cases"], "missing_at_growth": grew["event"]["missing"], "rejected_revoked_offer": True,
            "admissions": [{"fact": grant["fact"], "cases": grant["claim"]["cases"],
                            "candle_event": grant["event_sha256"]} for grant in (extra, west)],
            "next_call": called["event"]["question"], "value": done["event"]["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
