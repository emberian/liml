"""A recipient teaches a saved instrument to ask about a previously invisible cut."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from runtime.mesh import Mesh, local_member
from runtime.observations import TRACE_ADDRESS
from runtime.vat import Kernel, Vat


def recording(events):
    vat = Vat(Kernel(ROOT / "cake/vat-worker"))
    vat.turn({"op": "suspend", "slot": "lhs", "code": ["first"]})
    for event in events:
        vat.turn({"op": "step", "event": event})
    receipt = vat.turn({"op": "issue", "target": "arrival"})
    result = vat.turn({"op": "resume", "receipt": receipt})
    return result, vat.turn({"op": "snapshot"})


def ask(world, root, method, arg):
    return {"ask": {"world": world, "root": root, "method": method, "arg": arg}}


def show(directory):
    publisher, archive, navigator, recipient = 1, 2, 3, 4
    members = {world: local_member(world, directory / f"{world}.db")
               for world in (publisher, archive, navigator, recipient)}
    with Mesh(members) as mesh:
        def at(world, op, **fields):
            return mesh.invoke(world, {"op": op, **fields})

        for root, middle in ((10, "idle"), (11, "swap")):
            old_answer, image = recording(["idle", middle, middle, "grow"])
            at(archive, "publish-image", root=root, image=image)
            print(f"Original capture {root} returned {old_answer}.")

        # The publisher receives a reading and emits a way of taking it again.
        # Field 0 in the template is the future recipient's first answer.
        template = [
            ask({"param": "owner"}, {"param": "root"}, TRACE_ADDRESS, {"param": "cut"}),
            {"put": {"key": 0, "version": 0, "value": {"field": [0, "answer"]}, "cite": [0]}},
        ]
        publisher_program = [ask(archive, 10, TRACE_ADDRESS, 1), {"emit": {
            "program": template,
            "bind": {"owner": {"field": [0, "world"]}, "root": {"field": [0, "root"]},
                     "cut": {"field": [0, "arg"]}},
            "cite": [0],
        }}]
        at(publisher, "start", branch=1, program=publisher_program)
        mesh.advance(publisher, 1)
        form = mesh.advance(publisher, 1)["form"]
        print("Publisher emitted a reader specialized to the origin of its own measurement.")
        at(recipient, "plant", branch=1, form=form)

        # A recipient replaces the original single read by a two-world protocol.
        # The navigator's answer selects a cut; the original write must now use
        # the archive's answer, not the newly inserted navigator's answer.
        at(navigator, "publish", root=7, entries=[[1, 0, 2]])
        fragment = [ask(navigator, 7, 1, 0),
                    ask(archive, {"param": "recording"}, TRACE_ADDRESS, {"field": [0, "answer"]})]
        instrument = at(recipient, "refine", branch=1, pc=0, fragment=fragment)
        for branch, root in ((2, 10), (3, 11)):
            at(recipient, "plant", branch=branch, form=instrument)
            cut = mesh.advance(recipient, branch)["statement"][-1]
            need = mesh.advance(recipient, branch)
            if need != {"op": "need", "params": ["recording"]}:
                raise RuntimeError(f"unexpected open question: {need}")
            at(recipient, "fill", branch=branch, bindings={"recording": root})
            row = mesh.advance(recipient, branch)["statement"]
            edit = mesh.advance(recipient, branch)
            if edit["citations"] != [row] or edit["value"] != row[-1]:
                raise RuntimeError("the revised program lost the grounds of its write")
            print(f"New instrument at cut {cut}, capture {root}: "
                  f"{['Left', 'Right', 'Arrival'][row[-1]]}. Edit cites archive root {row[4]}.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        show(Path(directory))
