"""Ask whether one middle occurrence preserves both endpoints of a sealed survey reading."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.scoped_family import WEST_FACT, policy, survey_return
from examples.scoped_itinerary import CATALOG, DONOR, HOME, MID, PORT, members
from examples.scoped_observation import CASE
from examples.scoped_operation import var
from examples.scoped_support_menu import grants
from runtime import json_words
from runtime.mesh import Mesh
from runtime.scoped_warrant_trace import receipt_id


A, B, C = [7, 88], [1, 88], [4, 88]
ROOTS = {"direct": 401, "first": 402, "second": 403}
BASE = [[401, 0, 0], [401, 0, 1], [402, 0, 0], [402, 0, 1], [403, 0, 0], [403, 1, 1]]
EXTRA = [403, 0, 1]
DESK = 7


def mint(mesh, world, branch, head, choices):
    issued = mesh.send_scoped_ground(world, branch, head["ticket"], WEST_FACT)
    proof = mesh.receive_scoped_ground(issued)
    if proof["status"] != "ground-admitted" or proof["claim"]["cases"] != [[CASE, choices]]:
        raise ValueError("donor did not certify the expected occurrence table")
    return proof["event_sha256"]


def origin(mesh, seal, event):
    image = mesh.invoke(seal["world"], {"op": "root-info", "root": seal["root"]})["archive"]
    record, = [p for p in image["ground_origins"] if p["proof"]["event_sha256"] == event]
    return receipt_id(record)


def publish(mesh, world, branch, head, receipt, root):
    # Both programs deliberately return one reading for every alternative.
    reader = {"return": 96}
    return mesh.invoke(world, {"op": "publish-scoped-observation", "root": root, "branch": branch,
                               "ticket": head["ticket"], "fact": WEST_FACT, "label": CASE,
                               "source": CASE, "origin": receipt, "before": reader, "after": reader})


def prepare(directory, *, middle=B, middle_station=MID, end_station=PORT):
    desks = members(directory)
    replay = policy(WEST_FACT)
    home = {"world": HOME, "branch": 1, "root": 61}
    first_seal = {"world": middle_station, "branch": 3, "root": 62}
    second_seal = {"world": end_station, "branch": 5, "root": 64}
    with Mesh(desks) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [WEST_FACT[-1]]})
        # Both stations start from exactly the same settled B receipt.
        # A fresh purchase would create a distinct paid ticket at the seam.
        b = survey_return(mesh, HOME, 1, 0, grants([CASE, middle]))
        event = mint(mesh, HOME, 1, b, middle)
        a = mesh.carry_scoped(HOME, 1, home["root"], middle_station, 3, replay_policy=replay, live_policy=grants([CASE, A]))
        c = mesh.carry_scoped(HOME, 1, home["root"], end_station, 5, replay_policy=replay, live_policy=grants([CASE, C]))
        paid = origin(mesh, home, event)
        first = publish(mesh, middle_station, 3, a, paid, 91)
        second = publish(mesh, end_station, 5, c, paid, 92)
        if first["source_ticket"] != second["source_ticket"] or first["old_pairs"] != second["old_pairs"]:
            raise ValueError("the publications do not share the paid middle occurrence table")

        mesh.carry_scoped(middle_station, 3, first_seal["root"], end_station, 4, replay_policy=replay, live_policy=grants([CASE, middle]))
        owner = mesh.carry_scoped(end_station, 5, second_seal["root"], middle_station, DESK,
                                  replay_policy=replay, live_policy=policy(*BASE))

    return ({"seal": first_seal, "observation": first, "reverse": True}, {"seal": second_seal, "observation": second},
            owner["ticket"])


def consumers(evaluate, ticket):
    """Run two resident programs over exactly the same two authorized endpoints."""
    reports = {}
    for field in ("reading", "candidate"):
        program = {"return": var(field)}
        report = evaluate(ticket, consumer=program)
        observed = report["consumer"]
        if observed["program"] != program or report["uniform"]:
            raise ValueError("consumer report changed the program or the underlying occurrence test")
        reports[field] = {**observed, "missing_by_middle": [
            {"position": row["position"], "missing": row["readout_missing"]} for row in report["middle"]]}

    readings, candidates = reports["reading"], reports["candidate"]
    if readings["readings"] != [[0, 96], [1, 96]] or readings["uniform"] != [0, 1]:
        raise ValueError("either middle should preserve the common survey reading")
    if any(row["missing"] for row in readings["missing_by_middle"]):
        raise ValueError("a reachable survey reading was reported missing")
    expected = [{"position": 0, "missing": [{"reading": 88, "positions": [1]}]},
                {"position": 1, "missing": [{"reading": 4, "positions": [0]}]}]
    if candidates["readings"] != [[0, 4], [1, 88]] or candidates["uniform"] or candidates["missing_by_middle"] != expected:
        raise ValueError("each middle should miss the candidate reachable only through its sibling")
    return reports


def run(directory):
    first, second, ticket = prepare(directory)
    desks = members(directory)
    with Mesh({MID: desks[MID]}) as mesh:
        def evaluate(head, left=first, *, consumer=None):
            owner = {"branch": DESK, "ticket": head, "roots": ROOTS}
            request = {"op": "factor-scoped-observations", "first": left, "second": second,
                       "owner": owner, "origin": 0}
            if consumer is not None:
                request["consumer"] = consumer
            return mesh.invoke(MID, request)

        def recut(head, facts):
            return mesh.invoke(MID, {"op": "set-scoped-authority", "branch": DESK, "ticket": head,
                                     "replay_policy": policy(WEST_FACT), "live_policy": policy(*facts)})["ticket"]

        initial = evaluate(ticket)
        readouts = consumers(evaluate, ticket)
        try:
            evaluate(ticket, left=dict(first, reverse=False))
        except ValueError as error:
            if "middle" not in str(error):
                raise
        else:
            raise ValueError("two genuine publications joined at different middle cuts")
        funded = recut(ticket, [*BASE, EXTRA])
        granted = evaluate(funded)
        revoked = evaluate(recut(funded, []))
        try:
            evaluate(funded)
        except ValueError as error:
            if "stale" not in str(error):
                raise
        else:
            raise ValueError("revoked authority still passed under the prior full ticket")

    if (initial["direct"], initial["uniform"], initial["unliftable"]) != ([0, 1], [], []):
        raise ValueError("each target should initially have a lift through a different B occurrence")
    if granted["uniform"] != [0] or revoked["uniform"] != [] or revoked["direct"]:
        raise ValueError("the additional edge must fund exactly the first middle occurrence while granted")
    return {"cuts": [{"world": t["ticket"]["world"], "branch": t["ticket"]["branch"],
                      "pairs": t["pairs"]} for t in initial["tables"]],
            "middle_receipt": first["observation"]["origin"], "consumers": readouts,
            "certificates": [leg["certificate"] for leg in initial["publications"]],
            "direct": initial["direct"], "before": initial["middle"], "unliftable": initial["unliftable"],
            "after_grant": granted["middle"], "uniform_after_grant": granted["uniform"],
            "direct_after_revocation": revoked["direct"], "uniform_after_revocation": revoked["uniform"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
