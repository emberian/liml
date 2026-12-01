"""Carry a suspended public visit and a trusted paid section to another vat."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus import section_view_client as ui
from examples import clock_section, portable_clock_section as portable, presented_clock_port as clocks
from examples.scoped_family import WEST_FACT, policy
from examples.scoped_itinerary import MID, PORT, members
from runtime import json_words
from runtime.mesh import Mesh
from runtime.operation_program import encode_value


NAME = 40
DONOR_HANDLE, RECEIVER_HANDLE = 80, 95
SECTION, DONOR_VIEW, WEAK_VIEW, STRONG_VIEW = 617, 900, 901, 902


def _publish_view(mesh, world, root, point, handle=None):
    row = {"name": NAME, "point": point, "reading": True}
    if handle is not None:
        section = mesh.invoke(world, {"op": "root-info", "root": SECTION})
        group = next(g for g in section["classes"] if g["representative"] == point)
        # The issuer sees the private identity of the transported payment.
        # Only the alias it chooses for that payment enters a public query.
        token = next(t for _, bit, t in group["rows"]
                     if bit and section["proofs"][t]["world"] == MID and section["proofs"][t]["root"] == 602)
        row["origin"] = {"token": token, "as": handle}
    mesh.invoke(world, {"op": "publish-section-view", "root": root, "section": SECTION, "roster": [row]})
    return [{"query": name, "section_view": {"world": world, "root": root, "method": name}}
            for name in ("reading", "origin")]


def _query(mesh, world, branch, name, cut, **extra):
    return mesh.invoke(world, {"op": "start-environment-query", "branch": branch, "source": ui.source(),
                               "query": name, "argument": NAME, "cut": cut, **extra})


def _app_table(mesh, name, root, address, value):
    src, dst = ui.LEAVES[name]
    mesh.invoke(PORT, {"op": "publish", "root": root,
                       "entries": [[0, encode_value(src, address), encode_value(dst, value)]]})
    return [name, address, root, 0]


def _stage(mesh, writer, gate):
    stage = {"history": 912, "level": 0, "group": 0, "quantifier": "all",
             "key": writer, "query": gate, "cite": []}
    mesh.invoke(PORT, {"op": "start", "branch": writer, "program": [{"stage": stage}, {"regraft": {}}]})
    mesh.invoke(PORT, {"op": "grant", "branch": writer, "key": writer})
    assert mesh.advance(PORT, writer)["op"] == "stage"


def exercise(directory):
    """Use two independent on-disk journals in a fresh directory."""
    donor, receiver = Path(directory) / "donor", Path(directory) / "receiver"
    donor.mkdir()
    receiver.mkdir()
    clocks.exercise(donor, clocks.fund(donor))
    clock_section.exercise(donor)
    portable.receiving_port(receiver, clocks.fund(receiver, station=PORT, end=MID))
    return handoff(donor, receiver)


def handoff(donor, receiver):
    """Transfer from a prepared donor section to a separately funded receiving port."""
    with Mesh({MID: members(donor)[MID]}) as mesh:
        cut = _publish_view(mesh, MID, DONOR_VIEW, 2, DONOR_HANDLE)
        visit = _query(mesh, MID, 903, "visit", cut)
        assert visit["pending"] == [["visit", NAME], ["details", DONOR_HANDLE]]
        mesh.invoke(MID, {"op": "seal-environment-query", "branch": 903, "ticket": visit["ticket"], "root": 903})

    # Reopen the actual donor seal from disk. Only this public archive is
    # passed to the subscriber. The trusted issuer separately transports the
    # paid section asset and aligns it with PORT's own rooted clock.
    with Mesh({MID: members(donor)[MID]}) as mesh:
        archive = mesh.invoke(MID, {"op": "root-info", "root": 903})["archive"]
    assert {(n["name"], n["input"]) for n in archive["nodes"]} == {
        ("origin", NAME), ("details", DONOR_HANDLE), ("visit", NAME)}
    transfer = portable.exercise(donor, receiver)

    local = {PORT: members(receiver)[PORT]}
    with Mesh(local) as mesh:
        weak = _publish_view(mesh, PORT, WEAK_VIEW, 0)
        strong = _publish_view(mesh, PORT, STRONG_VIEW, 0, RECEIVER_HANDLE)
        reading = _query(mesh, PORT, 904, "inspect", weak)
        closed = _query(mesh, PORT, 905, "visit", weak, archive=archive)
        assert reading["value"] == 3 and closed["value"] == [False, 0]
        assert closed["reads"] == [["origin", NAME]]
        parked = _query(mesh, PORT, 906, "visit", strong, archive=archive)
        assert parked["pending"] == [["visit", NAME], ["details", RECEIVER_HANDLE]]
        mesh.invoke(PORT, {"op": "seal-environment-query", "branch": 906, "ticket": parked["ticket"], "root": 906})

    # The donor is still offline after another process restart. A receiver
    # callback answers the saved continuation at its newly disclosed handle.
    with Mesh(local) as mesh:
        saved = mesh.invoke(PORT, {"op": "root-info", "root": 906})["archive"]
        details = _app_table(mesh, "details", 910, RECEIVER_HANDLE, 29)
        opened = _query(mesh, PORT, 907, "visit", [*strong, details], archive=saved)
        assert opened["value"] == [True, 29]
        assert opened["reads"] == [["origin", NAME], ["details", RECEIVER_HANDLE]]

        # A different, independently granted application method supplies the
        # write decision. Both writers have the required local write capability.
        approval = _app_table(mesh, "app-action", 911, NAME, (True, 52))
        ready = _query(mesh, PORT, 908, "act", [*strong, approval])
        assert ready["value"] == [True, 52] and ready["reads"] == [["reading", NAME], ["app-action", NAME]]
        mesh.invoke(PORT, {"op": "publish-history", "root": 912, "events": [], "edges": []})
        for writer in (913, 914):
            _stage(mesh, writer, 908)
        written = mesh.advance(PORT, 913)["target"]
        assert written["value"] == 52 and written["query"]["proof"] == ready["proof"]

    with Mesh(local) as mesh:
        owner = mesh.invoke(PORT, {"op": "root-info", "root": 615})["owner"]
        mesh.invoke(PORT, {"op": "set-scoped-authority", "branch": owner["branch"], "ticket": owner["ticket"],
                           "replay_policy": policy(WEST_FACT), "live_policy": policy()})
        refused = mesh.advance(PORT, 914)
        assert refused["reason"] == "query-revoked"
        assert mesh.invoke(PORT, {"op": "target", "key": 914}) is None
        assert mesh.invoke(PORT, {"op": "target", "key": 913}) == written

    return {"paid_section_asset": transfer["section_asset"], "donor_world": MID, "receiver_world": PORT,
            "donor_pending": visit["pending"], "receiver_pending": parked["pending"],
            "weak_reading": reading["value"], "weak_visit": closed["value"], "strong_visit": opened["value"],
            "written": written["value"], "second_write_refused": refused["reason"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(exercise(directory), indent=2))
