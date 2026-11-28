"""Carry two equal-valued proof receipts to an independently rooted clock in a second vat."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from examples import clock_section as local_example, presented_clock_port as clocks
from examples.scoped_itinerary import MID, PORT, members
from examples.scoped_operation import call, var
from runtime import clock_section, json_words
from runtime.mesh import Mesh
from runtime.operation_program import OperationProgram


def hop_reader():
    """Resolve both components of an address under the receiving section's cut."""
    leaves = {k: clock_section.METHODS[k] for k in ("step-world", "step")}
    opt = clock_section.OPTION
    body = call("step-world", var("at"), "world", call("step", var("at"), "root",
                {"return": {"pair": [var("world"), var("root")]}}))
    read = OperationProgram.compile({"at": leaves["step"][0]}, leaves, ("Pair", opt, opt), body)
    return {"leaves": leaves, "programs": [["hop", read.source()]]}


def receiving_port(directory, survey):
    with Mesh({PORT: members(directory)[PORT]}) as mesh:
        def publish(op, **args):
            return mesh.invoke(PORT, {"op": op, **args})
        # Two classes with different physical coordinates from the source.
        chart = {"middle": clocks.rename([2, 5, 3, 4, 0, 1]), "end": clocks.rename([0, 1])}
        publish("publish-observation-game", root=301, charts=[chart], **survey)
        before = {"world": PORT, "root": 301, "axis": "end", "charts": [], "equations": []}
        after = dict(before, axis="middle", charts=[0], equations=[[[1], []]])
        return publish("publish-clock-port", root=615, before=before, after=after, carry={"return": 1},
                       generators=[], predicate={"return": False})


def exercise(donor, receiver):
    source, target = members(donor)[MID], members(receiver)[PORT]
    with Mesh({MID: source, PORT: target}) as mesh:
        asset = mesh.copy_clock_section(MID, 617, PORT, 618)
        assert mesh.copy_clock_section(MID, 617, PORT, 618) == asset
        try:
            mesh.invoke(PORT, {"op": "install-clock-section", "root": 100})
        except ValueError as err:
            assert "private" in str(err)
        else:
            raise AssertionError("unrouted section install accepted")

    # New processes, no source vat in this mesh. Position numbers alone
    # are wrong: donor 2 and 5 coincide, receiver 2 and 5 differ.
    with Mesh({PORT: target}) as mesh:
        def rpc(op, **args):
            return mesh.invoke(PORT, {"op": op, **args})
        def align(positions):
            return rpc("align-clock-section", root=616, asset=618, port=615, carry=positions, generators=[[1]])
        try:
            align(list(range(6)))
        except ValueError as err:
            assert "rooted clocks" in str(err)
        else:
            raise AssertionError("incompatible physical identification accepted")
        align([1, 5, 0, 2, 3, 4])

    with Mesh({PORT: target}) as mesh:
        section = mesh.invoke(PORT, {"op": "publish-clock-section", "root": 617, "port": 615,
                                     "spends": [], "imports": [{"transfer": 616}],
                                     "frustum": {"mode": "strict", "resident": {"return": True}}})
        merged = next(c for c in section["classes"] if c["representative"] == 0)
        assert merged["status"] == 3 and len(merged["rows"]) == 2
        receipts = [section["proofs"][t] for _, _, t in merged["rows"]]
        assert sorted(p["root"] for p in receipts) == [602, 607]
        assert all(p["world"] == MID and p["hops"] == [[MID, 616], [PORT, 616]] for p in receipts)
        imported = mesh.invoke(PORT, {"op": "root-info", "root": 618})
        assert len(imported["image"]["proofs"]) == 2 and imported["image"]["selected"] == [2]
        reader = hop_reader()
        cut = [{"query": k, "clock_section": {"world": PORT, "root": section["root"], "component": k}}
               for k in reader["leaves"]]
        for i, expected in enumerate(([[True, MID], [True, 616]], [[True, PORT], [True, 616]],
                                      [[False, 0], [False, 0]])):
            hop = mesh.invoke(PORT, {"op": "start-environment-query", "branch": 630 + i, "source": reader,
                                     "query": "hop", "argument": [0, [0, i]], "cut": cut})
            assert hop["value"] == expected
    return {"donor": asset["donor"], "receiver": [PORT, section["root"]], "section_asset": asset["sha256"],
            "truth": True, "proof_seals": sorted(p["root"] for p in receipts), "route": receipts[0]["hops"]}


if __name__ == "__main__":
    with TemporaryDirectory() as first, TemporaryDirectory() as second:
        donor, receiver = Path(first), Path(second)
        clocks.exercise(donor, clocks.fund(donor))
        local_example.exercise(donor)
        receiving_port(receiver, clocks.fund(receiver, station=PORT, end=MID))
        print(json_words.dumps(exercise(donor, receiver), indent=2))
