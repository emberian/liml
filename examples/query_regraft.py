"""Let a newly paid clock class decide a protected write under its original grant."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from examples import presented_clock_port as clocks
from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import DONOR, MID, members
from examples.scoped_observation_factor import DESK
from examples.scoped_operation import call, var
from runtime import clock_port, json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


def query_program():
    program = clocks.source()
    known, paid = {"fst": var("result")}, {"snd": var("result")}
    for name, decision in (("tariff", known), ("consent", paid)):
        result = {"return": {"pair": [decision, {"if": [paid, 23, 17]}]}}
        body = call("reconstruct", var("position"), "result", result)
        code = OperationProgram.compile({"position": "Nat"}, {"reconstruct": ("Nat", clock_port.STATUS)},
                                        ("Pair", "Bool", "Nat"), body)
        program["programs"].append([name, code.source()])
    return program


def exercise(directory):
    desks = members(directory)
    actors = {w: desks[w] for w in (MID, DONOR)}
    program = query_program()

    def command(mesh, op, **fields):
        return mesh.invoke(MID, {"op": op, **fields})
    def tick(mesh, writer):
        return mesh.advance(MID, writer)
    def stage(mesh, writer, key, query):
        source = [{"stage": {"history": 480, "level": 0, "group": 0, "quantifier": "all",
                             "key": key, "query": query, "cite": []}}, {"regraft": {}}]
        command(mesh, "start", branch=writer, program=source)
        command(mesh, "grant", branch=writer, key=key)
        assert tick(mesh, writer)["op"] == "stage"

    with Mesh(actors) as mesh:
        item = command(mesh, "root-info", root=303)
        methods = [{"query": k, "clock_port": {"world": MID, "root": 303, "component": k}}
                   for k in clock_port.METHODS]
        address, claim = clock_port.obligation(item, 3)
        offer = {"query": "choose", "argument": address, "claim": claim, "root": 493,
                 "clock_choice": {"world": MID, "root": 303}, "ask": {"world": DONOR, "root": 493}}
        pins = [*methods, offer]
        request = dict(branch=481, source=program, query="tariff", argument=5, cut=pins)
        pending = command(mesh, "start-environment-query", **request)
        assert pending["pending"][-1] == ["choose", address]
        screenshot = command(mesh, "seal-environment-query", branch=481, root=490, ticket=pending["ticket"])
        # Two openings of exactly this query stack admit different independent donors.
        other = dict(offer, root=494, ask={"world": DONOR, "root": 494})
        fork = command(mesh, "start-environment-query", **dict(request, branch=482, cut=[*methods, other]),
                       archive=screenshot["archive"])
        refused = command(mesh, "start-environment-query", **dict(request, branch=483, query="consent",
                                                                   cut=[*methods, other]))
        command(mesh, "publish-history", root=480, events=[], edges=[])
        for writer, key, query in ((501, 520, 481), (502, 520, 481), (503, 521, 482),
                                   (504, 522, 482), (505, 523, 482), (506, 524, 483)):
            stage(mesh, writer, key, query)
        assert tick(mesh, 501)["op"] == "await-query" and command(mesh, "target", key=520) is None
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 493, "candidates": [1]})
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": 494, "candidates": [0]})
        tickets = [mesh.send_environment_witness(MID, q["ticket"]["branch"], q["ticket"])
                   for q in (pending, fork, refused)]
    with Mesh(actors) as mesh:
        paid, alternative, declined = [mesh.receive_environment_witness(t) for t in tickets]
        assert [r["value"] for r in (paid, alternative, declined)] == [[True, 23], [True, 17], [False, 17]]
        command(mesh, "revoke", branch=504, key=522)
        command(mesh, "grant", branch=504, key=522)
    with Mesh({MID: desks[MID]}) as mesh:
        left, right = (tick(mesh, b)["target"] for b in (501, 503))
        assert [left["value"], right["value"]] == [23, 17]
        assert [left["query"]["proof"], right["query"]["proof"]] == [paid["proof"], alternative["proof"]]
        assert tick(mesh, 502)["reason"] == "version"
        assert tick(mesh, 504)["reason"] in ("identity", "revoked")
        assert tick(mesh, 506)["reason"] == "query-declined"

        # Replacing an interpretation and then restoring it retires the original stage.
        stage(mesh, 507, 525, 481)
        rebound = command(mesh, "renew-environment-query", branch=481, ticket=paid["ticket"], cut=methods)
        ready = command(mesh, "renew-environment-query", branch=481, ticket=rebound["ticket"],
                        cut=[*methods, {k: v for k, v in offer.items() if k != "ask"}])
        assert ready["value"] == [True, 23] and tick(mesh, 507)["reason"] == "query-rebound"
        archived = command(mesh, "root-info", root=left["query"]["seal"])
        assert archived["ticket"] == paid["ticket"] and archived["archive"]["format"] == "environment-query/1"

        # Editing a reached survey owner invalidates the completed live query, including
        # on a cold host with no donor present. Its previously issued proof still exists.
        command(mesh, "set-scoped-authority", branch=DESK, ticket=item["owner"]["ticket"],
                replay_policy=policy(WEST_FACT), live_policy=policy())
        assert tick(mesh, 505)["reason"] == "query-revoked"
        assert all(command(mesh, "target", key=k) is None for k in (522, 523, 524, 525))
    return {"suspended": pending["pending"][-1][0], "paid_class": claim["cases"][0][0],
            "payloads": [left["value"], right["value"]], "source_proofs": [paid["proof"], alternative["proof"]],
            "same_target_second_writer": "version", "declined_target": None,
            "after_rebinding": "query-rebound", "after_clock_revocation": "query-revoked"}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        path = Path(directory)
        clocks.exercise(path, clocks.fund(path))
        print(json_words.dumps(exercise(path), indent=2))
