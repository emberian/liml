"""Transport a typed clock warrant between two trusted vats and rejudge it offline."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime import json_words
from runtime.mesh import Mesh, local_member


def demo(directory):
    source, receiver = 7, 8
    original, alias = 91, 53
    members = {w: local_member(w, directory / f"{w}.db") for w in (source, receiver)}
    claims = [{"cut": 1, "modulus": 0}, {"cut": 1, "modulus": 0},
              {"cut": 1, "modulus": 3}, {"cut": 3, "modulus": 0}]
    quote = dict(type={"claim": 0}, term={"var": len(claims)})
    publication = dict(op="publish-circle-warrant", root=original, case="old",
                       input=1, path=[3, -4, 1, 0], cut=3, claims=claims, continuation=quote)
    with Mesh(members) as mesh:
        ungrounded = mesh.invoke(source, publication)
        origin_grounds = [[original, 0, 8], [original, 2, 1], [original, 3, 2]]
        assert ungrounded["missing"] == origin_grounds
        mesh.invoke(source, dict(op="growth-cut", version=0, facts=origin_grounds))
        frozen = mesh.invoke(source, publication)
        assert frozen == dict(status="published", cut_version=1, value=8,
                              type={"ground": [{"lit": original}, {"lit": 0}]})
        assert mesh.copy_circle_warrant(source, original, receiver, alias) == dict(world=source, root=original)
        try:
            mesh.invoke(source, dict(publication, path=[3, -4, 1, 0, 0]))
        except ValueError as refusal:
            assert "immutable root" in str(refusal)
        else:
            raise AssertionError("a different future itinerary reused the originating pin")

    # There is no source member configured after relocation. Local receiving
    # facts concern the alias. Copying a proof has not installed those facts.
    with Mesh({receiver: members[receiver]}) as mesh:
        def judge(law):
            return mesh.invoke(receiver, dict(op="judge-circle-warrant", root=alias, case=law))

        def change(version, facts):
            mesh.invoke(receiver, dict(op="growth-cut", version=version, facts=facts))

        old = [[alias, 0, 8], [alias, 2, 1], [alias, 3, 2]]
        assert judge("old")["missing"] == old
        change(0, old)
        assert judge("old")["value"] == 8
        changed = judge("grown")
        assert changed["changed"] == [0, 1] and changed["frame"]["trace"] == [-2, 2, 1]
        assert changed["missing"] == [[alias, 0, 3]]
        # Replace the obsolete reading; the two copies of claim 0 need one ground.
        grown = [changed["missing"][0], *old[1:]]
        change(1, grown)
        repaired = judge("grown")
        assert repaired["value"] == 3 and repaired["type"] == {"ground": [{"lit": alias}, {"lit": 0}]}
        assert judge("old")["missing"] == [[alias, 0, 8]]
        # Even an invariant predicate still has to hold at this receiving cut.
        change(2, [grown[0], grown[2]])
        revoked = judge("grown")
        assert revoked["missing"] == [[alias, 2, 1]] and "value" not in revoked
    return dict(origin=frozen, refoliated=changed, repaired=repaired, revoked=revoked)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(demo(Path(directory)), indent=2))
