"""Seal the author's actual query branch and reopen its derivation inside another vat."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.query_citations import review_source
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import encode_value


def run(directory):
    west, east = 17, 29
    branch = 1
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (west, east)}
    code = review_source()

    def pin(mesh, world, root, name, argument, value):
        source, result = code["leaves"][name]
        mesh.invoke(world, {"op": "publish", "root": root,
                            "entries": [[0, encode_value(source, argument), encode_value(result, value)]]})
        return [name, argument, root, 0]

    def start(mesh, world, cut, **extra):
        return mesh.invoke(world, {"op": "start-environment-query", "source": code, "branch": branch,
                                   "query": "review", "argument": 1, "cut": cut, **extra})

    def renew(mesh, world, hold, cut):
        return mesh.invoke(world, {"op": "renew-environment-query", "branch": branch,
                                   "ticket": hold["ticket"], "cut": cut})

    def resolve(mesh, world, head, ref):
        return mesh.invoke(world, {"op": "resolve-environment-query", "branch": branch,
                                    "ticket": head["ticket"], "reference": ref})

    with Mesh({west: members[west]}) as mesh:
        old_cut = [pin(mesh, west, 1, "depot", 1, 10), pin(mesh, west, 2, "manifest", 10, [7, 301])]
        first = start(mesh, west, old_cut)
        old_ref = first["pending"][-1][1]
        allowed = [*old_cut, pin(mesh, west, 3, "reviewed", old_ref, True)]
        approved = renew(mesh, west, first, allowed)
        assert renew(mesh, west, first, allowed) == dict(approved, duplicate=True)
        old_claim = resolve(mesh, west, approved, old_ref)["conclusion"]
        assert approved["value"] == [old_claim, True]
        mesh.invoke(west, {"op": "seal-environment-query", "branch": branch,
                           "ticket": approved["ticket"], "root": 7})
        seal = mesh.invoke(west, {"op": "root-info", "root": 7})

    with Mesh({east: members[east]}) as mesh:
        new_cut = [pin(mesh, east, 1, "depot", 1, 20), pin(mesh, east, 2, "manifest", 20, [7, 302])]
        held = start(mesh, east, new_cut, archive=seal["archive"])
        assert held["status"] == "pending" and held["pending"][0] == ["review", 1]
        assert ["review", 1, 1] in held["reused"]
        service, new_ref = held["pending"][-1]
        assert service == "reviewed" and new_ref != old_ref
        assert resolve(mesh, east, held, new_ref)["conclusion"] == old_claim
        assert resolve(mesh, east, held, old_claim)["value"] == 7

    with Mesh({east: members[east]}) as mesh:
        saved = mesh.invoke(east, {"op": "inspect-environment-query", "branch": branch})
        assert saved["ticket"] == held["ticket"]
        current = [*new_cut, pin(mesh, east, 3, "reviewed", new_ref, False)]
        landed = renew(mesh, east, saved, current)
        assert landed["value"] == [old_claim, False]
        revoked = renew(mesh, east, landed, new_cut)
        assert revoked["pending"] == [["review", 1], ["reviewed", new_ref]]
        try:
            renew(mesh, east, saved, current)
        except ValueError as error:
            assert "stale or foreign" in str(error)
        else:
            raise AssertionError("an old transition restored withdrawn evidence")
    return {"prior_vat": west, "receiver": east, "same_statement": f"{old_claim:064x}",
            "old_proof": f"{old_ref:064x}", "new_proof": f"{new_ref:064x}",
            "reused_by_review": 1, "old_decision": approved["value"][1],
            "new_decision": landed["value"][1], "revocation_parks_at": revoked["pending"][-1][0]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
