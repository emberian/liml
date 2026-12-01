"""Compose completed past queries after both live producers have lost their results."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from examples.scoped_operation import call, var
from runtime import json_words
from runtime.environment_history import HISTORICAL
from runtime.mesh import Mesh, local_member
from runtime.operation_program import encode_value


ADDRESS = ["Pair", "Nat", "Bool"]
READING = ["Pair", "Bool", "Nat"]


def sources():
    sample = {"meter": [ADDRESS, READING]}
    sampler = {"inputs": {"at": ADDRESS}, "result": READING, "operations": sample,
               "body": call("meter", var("at"), "row", {"return": var("row")})}
    steps = {"done": ["Nat", "Bool"], "next": ["Nat", "Nat"], "read": ["Nat", READING]}
    descend = call("next", var("at"), "later",
                   call("route", var("later"), "row", {"return": var("row")}))
    route = {"inputs": {"at": "Nat"}, "result": READING, "operations": {**steps, "route": ["Nat", READING]},
             "body": call("done", var("at"), "stop", {"if": [var("stop"),
                          call("read", var("at"), "row", {"return": var("row")}), descend]})}
    archive = {"prior-sample": [ADDRESS, READING], "prior-route": ["Nat", READING]}
    review = {"inputs": {"at": ADDRESS}, "result": ["Pair", "Nat", "Nat"], "operations": archive,
              "body": call("prior-sample", var("at"), "sample",
                           call("prior-route", 1, "end", {"return": {"pair":
                                [{"snd": var("sample")}, {"snd": var("end")}]}}))}
    return ({"leaves": sample, "programs": [["sample", sampler]]},
            {"leaves": steps, "programs": [["route", route]]},
            {"leaves": archive, "programs": [["review", review]]})


def historical(alias, world, root, proof):
    return {"query": alias, "historical": {"world": world, "root": root, "proof": proof}}


def run(directory):
    world = 29
    members = {world: local_member(world, directory / "owner.sqlite")}
    sampler, router, reviewer = sources()
    at = [3, True]

    def start(mesh, branch, code, query, argument, cut, **extra):
        return mesh.invoke(world, {"op": "start-environment-query", "branch": branch, "source": code,
                                   "query": query, "argument": argument, "cut": cut, **extra})

    def renew(mesh, previous, cut):
        ticket = previous["ticket"]
        return mesh.invoke(world, {"op": "renew-environment-query", "branch": ticket["branch"],
                                   "ticket": ticket, "cut": cut})

    def resolve(mesh, head, proof):
        ticket = head["ticket"]
        return mesh.invoke(world, {"op": "resolve-environment-query", "branch": ticket["branch"],
                                   "ticket": ticket, "reference": proof})

    def seal(mesh, head, root):
        ticket = head["ticket"]
        mesh.invoke(world, {"op": "seal-environment-query", "branch": ticket["branch"],
                            "ticket": ticket, "root": root})

    def pin(mesh, root, code, operation, argument, value):
        domain, result = code["leaves"][operation]
        entry = [0, encode_value(domain, argument), encode_value(result, value)]
        mesh.invoke(world, {"op": "publish", "root": root, "entries": [entry]})
        return [operation, argument, root, 0]

    with Mesh(members) as mesh:
        old = start(mesh, 1, sampler, "sample", at, [pin(mesh, 1, sampler, "meter", at, [True, 41])])
        seal(mesh, old, 20)
        same = renew(mesh, old, [pin(mesh, 7, sampler, "meter", at, [True, 41])])
        assert same["statement"] == old["statement"] and same["proof"] != old["proof"]
        replaced = renew(mesh, same, [pin(mesh, 2, sampler, "meter", at, [False, 42])])
        assert old["proof"] != replaced["proof"] and replaced["value"] == [False, 42]
        withdrew = renew(mesh, replaced, [])
        assert withdrew["pending"][-1] == ["meter", at]

        steps = [pin(mesh, 3, router, "done", 1, False), pin(mesh, 4, router, "next", 1, 2),
                 pin(mesh, 5, router, "done", 2, True)]
        last = pin(mesh, 6, router, "read", 2, [False, 71])
        route = start(mesh, 2, router, "route", 1, [*steps, last], stage=2)
        assert route["value"] == [False, 71]
        child = resolve(mesh, route, route["proof"])["premises"][0]
        seal(mesh, route, 30)
        partial = renew(mesh, route, steps)
        assert partial["pending"][-1] == ["read", 2] and partial["proof"] is None
        assert resolve(mesh, partial, child)["kind"] == "query-derivation/1"
        seal(mesh, partial, 31)

    # A new process has neither producer's native cursors nor its old live grants.
    with Mesh(members) as mesh:
        pins = [historical("prior-sample", world, 20, old["proof"]),
                historical("prior-route", world, 30, route["proof"])]
        view = start(mesh, 3, reviewer, "review", at, pins)
        assert view["value"] == [41, 71]
        premises = resolve(mesh, view, view["proof"])["premises"]
        assert len(premises) == 2
        for leaf, source, root in zip(premises, (old, route), (20, 30)):
            ticket = source["ticket"]
            assert resolve(mesh, view, leaf)["origin"] == [
                world, root, HISTORICAL, ticket["branch"], ticket["revision"], source["statement"], source["proof"]]
        withheld = renew(mesh, view, pins[:1])
        assert withheld["pending"][-1] == ["prior-route", 1]
        resumed = renew(mesh, withheld, pins)
        assert resumed["value"] == view["value"] and resumed["proof"] == view["proof"]
        other = [3, False]
        missing = start(mesh, 4, reviewer, "review", other, pins)
        assert missing["pending"][-1] == ["prior-sample", other]

        def refuse(code, name, arg, offered, reason):
            try:
                start(mesh, 10, code, name, arg, offered)
            except ValueError as error:
                assert reason in str(error), str(error)
            else:
                raise AssertionError(f"accepted invalid historical binding for {name}")

        refuse(reviewer, "review", at, [historical("prior-sample", world, 20, same["proof"])],
               "completed root proof")
        refuse(reviewer, "review", at, [pins[0], historical("prior-route", world, 30, child)],
               "completed root proof")
        refuse(reviewer, "review", at, [pins[0], historical("prior-route", world, 31, child)],
               "pending historical query")
        refuse(reviewer, "review", at, [historical("prior-sample", world + 1, 20, old["proof"])],
               "local issuer")
        wrong = {"leaves": {"prior-sample": [ADDRESS, "Bool"]}, "programs": []}
        refuse(wrong, "prior-sample", at, pins[:1], "different argument or result type")
        # Recheck that importing the old value issued no grant to the live producers.
        for branch, expected in ((1, withdrew), (2, partial)):
            current = mesh.invoke(world, {"op": "inspect-environment-query", "branch": branch})
            assert current["ticket"] == expected["ticket"] and current["status"] == "pending"

    return {"past_readings": view["value"], "last_live_sample": replaced["value"],
            "source_frontiers": [withdrew["pending"][-1], partial["pending"][-1]],
            "historical_seals": [20, 30], "withheld_at": withheld["pending"][-1],
            "other_address": missing["pending"][-1], "restored_same_proof": resumed["proof"] == view["proof"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
