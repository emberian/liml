"""Reissue an authored subscriber against new paid views while its donor is offline."""

from contextlib import closing
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus import section_view_client
from examples import clock_section, portable_clock_section, presented_clock_port as clocks
from examples.scoped_itinerary import MID, PORT, members
from examples.scoped_operation import call, var
from runtime import json_words, section_view
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


SIGNAL, ROUTE = 40, 58
METHODS = ["slot", "member", "reading", "step"]
PARENTS = (981, 982, 983)
WITHHELD_PARENT, WITHHELD_CHILD = 980, 988
ORIGINAL, EQUIVALENT, CHANGED = 984, 985, 986
QUERY_SEAL = 987


def subscriber():
    """On conflict, ask for the published route before issuing a route link."""
    body = call("reading", var("signal"), "status", {"if": [
        {"eq": [var("status"), 4]},
        call("step", {"pair": [var("route"), 7]}, "hop",
             {"if": [{"fst": var("hop")}, {"return": 1}, {"return": 0}]}),
        {"return": 0},
    ]})
    source = OperationProgram.compile({"signal": "Nat", "route": "Nat"},
                                      {k: section_view.METHODS[k] for k in ("reading", "step")},
                                      "Nat", body).source()
    return {"resident": source, "inputs": {"signal": SIGNAL, "route": ROUTE},
            "alternatives": [
                [{"name": 5, "from": SIGNAL, "reading": True}],
                [{"name": 9, "from": ROUTE, "reading": True,
                  "path": [{"index": 11, "from": 7, "expect": 300, "as": 99}]}],
            ]}


def _copy_parents(donor, receiver):
    with Mesh({MID: members(donor)[MID], PORT: members(receiver)[PORT]}) as mesh:
        # PORT's own survey supplies the receiving authority. Its section
        # has no payments or roster; the published parent answers come from MID.
        mesh.invoke(PORT, {"op": "publish-clock-section", "root": 970, "port": 615,
                           "spends": [], "imports": [], "frustum": {"mode": "strict", "resident": {"return": True}}})
        mesh.invoke(PORT, {"op": "publish-section-view", "root": 971, "section": 970,
                           "roster": [], "methods": METHODS, "portable": True})
        origins = []
        for pos, (section, parent) in enumerate(zip((611, 617, 618), PARENTS)):
            item = mesh.invoke(MID, {"op": "root-info", "root": section})
            cases = next(c for c in item["classes"] if c["representative"] == 2)
            origins.append(sorted(item["proofs"][t]["root"] for _, _, t in cases["rows"]))
            assert int(cases["status"]) == (3, 3, 4)[pos]
            roster = [{"name": SIGNAL, "point": 2, "reading": True}]
            if pos:
                # The new parent offers a second named route. The selector
                # first reaches it on the conflicting reading.
                token = next(t for _, bit, t in cases["rows"] if bit and item["proofs"][t]["route"])
                roster.append({"name": ROUTE, "point": 2, "reading": True, "path": [
                    {"index": 7, "token": token, "offset": 0, "as": 300}]})
            mesh.invoke(MID, {"op": "publish-section-view", "root": parent, "section": section,
                              "roster": roster, "methods": METHODS, "portable": True})
            mesh.copy_section_interface(MID, parent, PORT, as_root=parent, sponsor=971)
            if section == 618:
                # Both conflict parents answer every old question identically.
                # Only this grant for the newly reached index differs.
                without_hop = [roster[0], {"name": ROUTE, "point": 2, "reading": True}]
                mesh.invoke(MID, {"op": "publish-section-view", "root": WITHHELD_PARENT, "section": section,
                                  "roster": without_hop, "methods": METHODS, "portable": True})
                mesh.copy_section_interface(MID, WITHHELD_PARENT, PORT, as_root=WITHHELD_PARENT, sponsor=971)
    assert origins == [[602], [602, 607], [602, 606]]
    return origins


def _records(receiver):
    # Custodian audit of the immutable journal bytes, outside the subscriber's cut.
    uri = (receiver / f"{PORT}.sqlite").resolve().as_uri() + "?mode=ro"
    with closing(sqlite3.connect(uri, uri=True)) as db:
        roots = [str(r) for r in (ORIGINAL, EQUIVALENT, CHANGED, WITHHELD_CHILD)]
        bindings = {int(root): value for root, value in db.execute(
            "SELECT root,binding FROM section_views WHERE root IN (?,?,?,?)", roots)}
        seal = db.execute("SELECT content FROM roots WHERE id=?", (str(QUERY_SEAL),)).fetchone()[0]
    return bindings, seal


def _ask(mesh, branch, root, name, argument, method):
    cut = [{"query": method, "section_view": {"world": PORT, "root": root, "method": method}}]
    source = section_view_client.source()
    source["leaves"]["member"] = list(section_view.METHODS["member"])
    return mesh.invoke(PORT, {"op": "start-environment-query", "branch": branch,
                              "source": source, "query": name, "argument": argument, "cut": cut})


def handoff(donor, receiver):
    """Start with the donor's three paid sections and the independently funded receiving port."""
    receiver = Path(receiver)
    payments = _copy_parents(donor, receiver)
    local = {PORT: members(receiver)[PORT]}
    with Mesh(local) as mesh:
        mesh.invoke(PORT, {"op": "derive-section-view", "root": ORIGINAL, "parent": PARENTS[0],
                           "program": subscriber(), "methods": METHODS, "reissuable": True})
        result = _ask(mesh, 990, ORIGINAL, "inspect", 5, "reading")
        assert result["value"] == 3 and result["reads"] == [["reading", 5]]
        original_seal = mesh.invoke(PORT, {"op": "seal-environment-query", "branch": 990,
                                           "root": QUERY_SEAL, "ticket": result["ticket"]})
    saved, archived = _records(receiver)
    old = json_words.loads(saved[ORIGINAL])
    assert old["selection"] == [{"method": "reading", "argument": SIGNAL, "answer": 3}]
    assert old["trace"] == [[1, SIGNAL, 0], [2, SIGNAL, 0]]

    with Mesh(local) as mesh:
        for root, parent in ((EQUIVALENT, PARENTS[1]), (CHANGED, PARENTS[2]), (WITHHELD_CHILD, WITHHELD_PARENT)):
            # The request carries only the new parent and a saved program root.
            mesh.invoke(PORT, {"op": "derive-section-view", "root": root, "parent": parent, "previous": ORIGINAL})
        same = _ask(mesh, 991, EQUIVALENT, "inspect", 5, "reading")
        assert same["value"] == 3 and same["reads"] == [["reading", 5]]
        switched = _ask(mesh, 992, CHANGED, "step", [9, 11], "step")
        assert switched["value"] == [True, 99] and switched["reads"] == [["step", [9, 11]]]
        assert _ask(mesh, 993, CHANGED, "inspect", 9, "reading")["value"] == 4
        assert _ask(mesh, 994, CHANGED, "inspect", 5, "reading")["value"] == 0
        assert _ask(mesh, 995, WITHHELD_CHILD, "inspect", 5, "reading")["value"] == 4
        assert _ask(mesh, 996, WITHHELD_CHILD, "step", [9, 11], "step")["value"] == [False, 0]
        # Read both old question addresses against both replacements. They
        # agree at every address on the original tape while their children differ.
        for branch, parent in ((997, PARENTS[2]), (999, WITHHELD_PARENT)):
            assert _ask(mesh, branch, parent, "inspect", SIGNAL, "reading")["value"] == 4
            assert _ask(mesh, branch + 1, parent, "member", SIGNAL, "member")["value"] is True
        sealed = mesh.invoke(PORT, {"op": "root-info", "root": QUERY_SEAL})
        assert sealed == original_seal

    now, reopened = _records(receiver)
    assert now[ORIGINAL] == saved[ORIGINAL] and reopened == archived
    stable, changed, withheld = (json_words.loads(now[r]) for r in (EQUIVALENT, CHANGED, WITHHELD_CHILD))
    assert (stable["selection"], stable["trace"], stable["rows"]) == (old["selection"], old["trace"], old["rows"])
    first = stable["regraft"]
    assert first["same_selection"] and first["same_rows"] and first["first_change"] is None
    assert first["new_reads"] == first["dropped_reads"] == []
    assert first["transport"] == "reused" and first["prefix"] == len(old["selection"] + old["acquired"])
    assert first["previous_ordinal"] == first["ordinal"] == 0
    assert changed["selection"] == [{"method": "reading", "argument": SIGNAL, "answer": 4},
                                    {"method": "step", "argument": [ROUTE, 7], "answer": [True, 300]}]
    assert changed["trace"] == [[1, ROUTE, 0], [2, ROUTE, 0], [4, ROUTE, 7]]
    assert changed["rows"] == [[9, 4, None, [[11, 99]]]]
    delta = changed["regraft"]
    assert delta["previous"] == first["previous"] == ORIGINAL
    assert not delta["same_selection"] and not delta["same_rows"] and delta["prefix"] == 0
    assert delta["transport"] == "recomputed" and (delta["previous_ordinal"], delta["ordinal"]) == (0, 1)
    assert delta["first_change"] == {"before": old["selection"][0], "after": changed["selection"][0]}
    assert {"method": "step", "argument": [ROUTE, 7]} in delta["new_reads"]
    assert {"method": "member", "argument": SIGNAL} in delta["dropped_reads"]
    assert withheld["selection"] == [changed["selection"][0],
                                     {"method": "step", "argument": [ROUTE, 7], "answer": [False, 0]}]
    assert withheld["rows"] == [[5, 4, None, []]] and withheld["regraft"]["ordinal"] == 0
    return {"source_payment_seals": payments, "receiver_world": PORT, "original_name": 5, "original_reading": 3,
            "agreement_preserved_rows_and_reads": True, "changed_selector_reads": changed["selection"],
            "changed_name": 9, "changed_step": switched["value"], "withheld_step_child_name": 5,
            "original_query_seal_preserved": QUERY_SEAL}


def exercise(directory):
    donor, receiver = Path(directory) / "donor", Path(directory) / "receiver"
    donor.mkdir()
    receiver.mkdir()
    clocks.exercise(donor, clocks.fund(donor))
    clock_section.exercise(donor)
    portable_clock_section.receiving_port(receiver, clocks.fund(receiver, station=PORT, end=MID))
    return handoff(donor, receiver)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(exercise(directory), indent=2))
