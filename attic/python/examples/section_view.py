"""Run the same public clock program over two different private payment histories."""
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus import section_view_client as ui
from examples import clock_section as sections, presented_clock_port as clocks
from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import MID, members
from examples.scoped_observation_factor import DESK
from examples.scoped_operation import var
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import encode_value


NAME, SILENT, ORIGIN, HOP, PUBLIC_ROOT = 40, 41, 80, 300, 730
METHODS = ("member", "slot", "reading", "origin", "step")


def _fork(base, directory):
    directory.mkdir()
    database = f"{MID}.sqlite"
    with sqlite3.connect((base / database).resolve().as_uri() + "?mode=ro", uri=True) as src:
        with sqlite3.connect(directory / database) as dst:
            src.backup(dst)


def _run(directory, extra_origin):
    def command(mesh, op, **fields):
        return mesh.invoke(MID, {"op": op, **fields})

    private_root = 720 + int(extra_origin)
    node = {MID: members(directory)[MID]}
    with Mesh(node) as mesh:
        # Both cuts retain the actual payment from seal 602, transported
        # through 616. Only the second has seal 607 via an additional clock.
        base = command(mesh, "root-info", root=615)
        imports = [{"section": 611, "along": [616]}]
        if extra_origin:
            end = base["source"]["after"]
            command(mesh, "publish-clock-port", root=722, before=end, after=end, generators=[[1]],
                    carry={"return": var("position")}, predicate={"return": False})
            imports.append({"section": 613, "along": [616, 722]})
        private = command(mesh, "publish-clock-section", root=private_root, port=615, spends=[], imports=imports,
                          frustum={"mode": "any", "resident": {"return": {"eq": [var("position"), 2]}}})
        row = next(r for r in private["classes"] if r["representative"] == 2)
        inventory = {private["proofs"][token]["root"]: (token, private["proofs"][token]["route"])
                     for _, bit, token in row["rows"] if bit == 1}
        assert set(inventory) == ({602, 607} if extra_origin else {602})
        assert inventory[602][1] == [616]
        if extra_origin:
            assert inventory[607][1] == [616, 722]
        token, route = inventory[607 if extra_origin else 602]

        # The two names disclose different capabilities at the very same
        # point. Even the private proof and hop behind each public alias
        # differ across these two possible histories of the same issuer.
        roster = [{"name": NAME, "point": 2, "reading": True, "origin": {"token": token, "as": ORIGIN},
                   "path": [{"token": token, "offset": len(route) - 1, "index": 7, "as": HOP}]},
                  {"name": SILENT, "point": 2, "reading": False}]
        publication = command(mesh, "publish-section-view", root=PUBLIC_ROOT, section=private_root, roster=roster)
        assert command(mesh, "root-info", root=PUBLIC_ROOT) == publication == {
            "kind": "section-view/1", "world": MID, "root": PUBLIC_ROOT}
        bindings = [{"query": name, "section_view": {"world": MID, "root": PUBLIC_ROOT, "method": name}}
                    for name in METHODS]
        program = ui.source()
        program["leaves"]["member"] = ["Nat", "Bool"]
        # Opening a public detail and approving an effect are application
        # decisions, independent of how many seals support the reading.
        for method, arg, answer, root in (("details", ORIGIN, 29, 731),
                                          ("app-action", NAME, (True, 52), 732)):
            src, dst = ui.LEAVES[method]
            command(mesh, "publish", root=root,
                    entries=[[0, encode_value(src, arg), encode_value(dst, answer)]])
            bindings.append([method, arg, root, 0])
        # Compare both positive disclosures and negative answers at physical
        # coordinates, old offsets, private roots and out-of-range ordinals.
        probes = [("slot", 0, [True, NAME]), ("slot", 1, [True, SILENT]), ("slot", 2, [False, 0]),
                  ("member", NAME, True), ("member", SILENT, True), ("member", 2, False),
                  ("reading", NAME, 3), ("reading", SILENT, 0), ("reading", 2, 0),
                  ("origin", NAME, [True, ORIGIN]), ("origin", SILENT, [False, 0]),
                  ("origin", 607, [False, 0]), ("step", [NAME, 7], [True, HOP]),
                  ("step", [NAME, 0], [False, 0]), ("step", [NAME, 1], [False, 0]),
                  ("step", [SILENT, 7], [False, 0]), ("row", 0, [True, [NAME, 3]]),
                  ("visit", NAME, [True, 29]), ("visit", SILENT, [False, 0]),
                  ("act", SILENT, [False, 0]), ("act", NAME, [True, 52])]
        evidence = []
        for i, (query, argument, expected) in enumerate(probes):
            branch = 740 + i
            result = command(mesh, "start-environment-query", branch=branch, source=program,
                             query=query, argument=argument, cut=bindings)
            assert result["value"] == expected, (query, argument, result["value"])
            if query == "act" and argument == SILENT:
                assert result["reads"] == [["reading", SILENT]]
            seal = command(mesh, "seal-environment-query", branch=branch, root=780 + i, ticket=result["ticket"])
            evidence.append((result["reads"], result["statement"], result["proof"], seal["archive"]))

        command(mesh, "publish-history", root=810, events=[], edges=[])
        # Same cut, but a direct application reply has no dependency on the
        # section. Its writer provides a control for consumption-sensitive revocation.
        independent = command(mesh, "start-environment-query", branch=804, source=program,
                              query="app-action", argument=NAME, cut=bindings)
        assert independent["reads"] == [["app-action", NAME]]
        for writer, gate in ((801, branch), (802, branch), (803, 804)):
            step = {"stage": {"history": 810, "level": 0, "group": 0, "quantifier": "all",
                              "key": writer, "query": gate, "cite": []}}
            command(mesh, "start", branch=writer, program=[step, {"regraft": {}}])
            command(mesh, "grant", branch=writer, key=writer)
            assert mesh.advance(MID, writer)["op"] == "stage"
        actual = mesh.advance(MID, 801)["target"]
        assert actual["value"] == 52 and actual["query"]["proof"] == result["proof"]

    # A sealed historical payment still exists after revocation. A cold
    # writer must check the receiving survey before it can enact the reply.
    with Mesh(node) as mesh:
        command(mesh, "set-scoped-authority", branch=DESK, ticket=base["owner"]["ticket"],
                replay_policy=policy(WEST_FACT), live_policy=policy())
        refused = mesh.advance(MID, 802)
        assert refused["reason"] == "query-revoked" and command(mesh, "target", key=802) is None
        unrelated = mesh.advance(MID, 803)["target"]
        assert unrelated["value"] == 52 and unrelated["query"]["proof"] == independent["proof"]
        assert command(mesh, "root-info", root=actual["query"]["seal"])["ticket"] == result["ticket"]
    return publication, evidence, sorted(inventory)


def exercise(baseline):
    """Start from the real journals produced by examples.clock_section.exercise."""
    with TemporaryDirectory() as tmp:
        left, right = (Path(tmp) / name for name in ("left", "right"))
        for fork in (left, right):
            _fork(baseline, fork)
        left_view, left_proofs, left_private = _run(left, False)
        right_view, right_proofs, right_private = _run(right, True)
        assert left_view == right_view
        assert left_proofs == right_proofs
    return {"private_payment_seals": [left_private, right_private], "public_roster": [NAME, SILENT],
            "equal_sealed_query_derivations": len(left_proofs), "authorized_payload": 52,
            "after_receiver_revocation": "query-revoked", "unconsumed_view_allows_application_write": True}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        baseline = Path(directory)
        clocks.exercise(baseline, clocks.fund(baseline))
        sections.exercise(baseline)
        print(json_words.dumps(exercise(baseline), indent=2))
