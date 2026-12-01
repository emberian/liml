"""Compare two survey readouts on every alternative at a carried, parked return.

Run with python3 examples/scoped_observation.py on a configured Candle host.
Route 7 is renumbered to 1. Clearance 88 stays available. The observers use
the calibration already returned to the original pilot. The second reader
adds the receiving ticket's epoch to the renumbered route's reading.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import WEST_FACT, policy, set_cut, survey_return
from examples.scoped_itinerary import CATALOG, DONOR, HOME, MID, PORT, members
from examples.scoped_operation import var
from examples.scoped_support_menu import grants
from runtime import json_words
from runtime.mesh import Mesh
from runtime.scoped_warrant_trace import receipt_id


CASE = 41
OLD, CURRENT = [7, 88], [1, 88]


def reader(*, translate=False, include_epoch=False):
    code = var("candidate")
    if translate:
        code = {"if": [{"eq": [code, 7]}, 1, code]}
    value = {"add": [code, {"evidence": [0, "answer"]}]}
    if include_epoch:
        surcharge = {"if": [{"eq": [var("candidate"), 88]}, 0, var("epoch")]}
        value = {"add": [value, surcharge]}
    return {"return": value}


def prepare(directory):
    desks = members(directory)
    replay = policy(WEST_FACT)
    with Mesh({w: desks[w] for w in (HOME, MID, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [WEST_FACT[-1]]})
        parked = survey_return(mesh, HOME, 1, 0, grants([CASE, OLD]))
        proof = mesh.receive_scoped_ground(mesh.send_scoped_ground(HOME, 1, parked["ticket"], WEST_FACT))
        assert proof["status"] == "ground-admitted" and proof["claim"]["cases"] == [[CASE, OLD]]
        mesh.carry_scoped(HOME, 1, 61, MID, 3, replay_policy=replay, live_policy=grants([CASE, CURRENT]))
        origin, = mesh.invoke(HOME, {"op": "root-info", "root": 61})["archive"]["ground_origins"]
        assert origin["proof"]["event_sha256"] == proof["event_sha256"]

    # The first custodian forwards the still-parked call and its original
    # proof without issuing any new measurement or requesting another proof.
    with Mesh({w: desks[w] for w in (MID, PORT)}) as mesh:
        carried = mesh.carry_scoped(MID, 3, 62, PORT, 5, replay_policy=replay, live_policy=grants([CASE, CURRENT]))
        retained, = mesh.invoke(MID, {"op": "root-info", "root": 62})["archive"]["ground_origins"]
        assert receipt_id(retained) == receipt_id(origin)
        assert [hop["world"] for hop in retained["route"]] == [HOME, MID]
    return {"origin": receipt_id(origin), "event": proof["event_sha256"], "ticket": carried["ticket"]}


def publish(directory, arrived):
    desks = members(directory)
    readouts = {}
    with Mesh({PORT: desks[PORT]}) as mesh:
        parked = mesh.invoke(PORT, {"op": "reopen-scoped", "branch": 5})
        assert parked["ticket"] == arrived["ticket"]
        cut = set_cut(mesh, PORT, 5, parked, policy(WEST_FACT), grants([CASE, CURRENT]))
        old_calibration = cut["event"]["journal"][0]
        assert old_calibration[-2:] == [7, 8] and cut["ticket"]["epoch"] == 1
        inspect = {"op": "inspect", "branch": 5}
        state = mesh.invoke(PORT, inspect)
        before = reader(translate=True, include_epoch=True)
        observers = [("renumbered", reader()), ("epoch-priced", reader(include_epoch=True))]
        for root, (name, after) in enumerate(observers, 90):
            publication = {"op": "publish-scoped-observation", "root": root, "branch": 5, "ticket": cut["ticket"],
                           "fact": WEST_FACT, "label": CASE, "origin": arrived["origin"], "source": CASE,
                           "before": before, "after": after}
            item = mesh.invoke(PORT, publication)
            assert item["ticket"] == cut["ticket"] and item["origin"] == arrived["origin"]
            readouts[name] = item
        assert mesh.invoke(PORT, {"op": "reopen-scoped", "branch": 5}) == cut
        observed = mesh.invoke(PORT, inspect)
        for key in ("live_policy", "replay_policy", "ground_payments"):
            assert observed.get(key) == state.get(key)
    return readouts


def verify_cold(directory, readouts):
    desks = members(directory)
    seal = {"world": PORT, "branch": 5, "root": 63}
    verify = {"op": "verify-scoped-observation", "seal": seal}

    def expect_refusal(mesh, item, reason):
        try:
            mesh.invoke(MID, dict(verify, observation=item))
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise AssertionError(f"missing refusal for {reason!r}")

    with Mesh({w: desks[w] for w in (PORT, MID)}) as mesh:
        # MID still holds its earlier survey seal. PORT published both
        # observations after MID forwarded the survey.
        expect_refusal(mesh, readouts["renumbered"], "imported scoped seal")
        mesh.carry_scoped(PORT, 5, seal["root"], MID, 7,
                          replay_policy=policy(WEST_FACT), live_policy=grants([CASE, CURRENT]))
    # Restart the recipient with only its database and the two verification kernels.
    with Mesh({MID: desks[MID]}) as mesh:
        # Both roots are in this seal. Try presenting the first genuine
        # certificate at the second publication's address.
        switched = dict(readouts["renumbered"], issuer=readouts["epoch-priced"]["issuer"])
        expect_refusal(mesh, switched, "not published in this independent seal")
        return {name: mesh.invoke(MID, dict(verify, observation=item)) for name, item in readouts.items()}


def run(directory):
    arrived = prepare(directory)
    readouts = publish(directory, arrived)
    verified = verify_cold(directory, readouts)
    return {"source_event": arrived["event"], "origin": arrived["origin"], "readouts": {
        name: {"before": item["old_pairs"], "after": item["new_pairs"], "added": item["certificate"]["added"],
               "lost": item["certificate"]["lost"], "source_epoch": item["source_ticket"]["epoch"],
               "destination_epoch": item["ticket"]["epoch"], "certificate": item["certificate"]["event_sha256"],
               "verified": verified[name]} for name, item in readouts.items()}}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
