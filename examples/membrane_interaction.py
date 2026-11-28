"""Render a rehydrated membrane's live citation, withdraw it, and bind a carried copy."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionNetBackend import CheckedRouting
from examples import membrane_vats as vats
from runtime import json_words
from runtime.interaction_net import InteractionNet, host_admission
from runtime.membrane_interaction import MembraneProjector, signal_name
from runtime.mesh import Mesh
from runtime.vat import Refused


FACES = ((0, "frozen", "words"), (2, "citation", "words"), ("value", "proposal", "nat"))


def screen(admission=host_admission):
    net = InteractionNet(lambda route: True, origin="cockpit", admission=admission)
    for _, sink, kind in FACES:
        net.node(sink, "hold", kind=kind)
    net.node("answer", "word", index=7)
    net.node("label", "render", kind="nat", template="Lens reading {}")
    net.node("panel", "view")
    net.connect("citation", "answer")
    net.connect("answer", "label")
    net.connect("label", "panel")
    return net


def attach(net, mesh, world, branch):
    bindings = {}
    for selector, sink, kind in FACES:
        provider = net.source(signal_name(world, branch, selector), kind)
        bindings[net.connect(provider, sink)] = selector
    return MembraneProjector(mesh, net, world, branch, bindings)


def draw(net, projector, expected_changes):
    queued = projector.refresh()
    if queued != expected_changes:
        raise ValueError(f"expected {expected_changes} changed membrane inputs, got {queued}")
    patches = []
    while net.pending():
        patches.extend(net.advance())
    return patches


def resume_with_pending(mesh, snapshot, admission=host_admission):
    """Resume a cockpit after its queued withdrawal was overtaken by a new reading."""
    def watch(net):
        bindings = {net.route(sink): selector for selector, sink, _ in FACES}
        return MembraneProjector(mesh, net, vats.SCREEN, vats.BRANCH, bindings)

    shadow = InteractionNet.resume(snapshot, lambda route: True, admission=admission)
    projector = watch(shadow)
    vats.publish(mesh, vats.LENS, 2, vats.LENS_EMPTY, [])
    vats.expect(mesh.poll_membrane(vats.SCREEN, vats.BRANCH, 2), "absent")
    if projector.refresh() != 2:
        raise ValueError("pending withdrawal did not address the row and result")
    # The graph still displays 100. Its two withdrawals survive the snapshot.
    saved = shadow.snapshot()
    vats.publish(mesh, vats.LENS, 3, vats.LENS_LAST, [[vats.LENS_METHOD, 41, 100]])
    latest = vats.expect(mesh.poll_membrane(vats.SCREEN, vats.BRANCH, 2), "ready", value=100)
    restored = InteractionNet.resume(saved, lambda route: True, admission=admission)
    draw(restored, watch(restored), 2)
    if restored.value("proposal") != 100 or restored.value("citation") != tuple(latest["observations"][2]):
        raise ValueError("a queued withdrawal outlived a fresh reading on the restored graph")


def run(directory, admission=None):
    if admission is None:
        with CheckedRouting() as checked:
            return run(directory, checked)
    frozen = vats.prepare(directory)
    net = screen(admission)
    with Mesh(vats.members(directory, (vats.SCREEN, vats.LAB))) as mesh:
        def poll(index):
            return mesh.poll_membrane(vats.SCREEN, vats.BRANCH, index)

        poll(1)
        vats.bind_lens(mesh)
        first = poll(2)
        projector = attach(net, mesh, vats.SCREEN, vats.BRANCH)
        patches = draw(net, projector, 3)
        early = projector.capture()
        if net.value("citation") != tuple(first["observations"][2]) or net.value("proposal") != 90:
            raise ValueError("panel did not receive the membrane's actual eight-word citation and proposal")
        draw(net, projector, 0)

        # Changing an upstream answer changes the address of the lens. The
        # old citation and proposed value disappear even before another reply.
        vats.publish(mesh, vats.SELECT, 1, vats.SELECT_SECOND, [[vats.SELECT_METHOD, vats.KEY, 41]])
        vats.expect(poll(1), "awaiting-channel")
        patches.extend(draw(net, projector, 2))
        if net.value("citation") is not None or net.value("proposal") is not None:
            raise ValueError("changed address left a historical result on screen")
        if net.value("frozen") != tuple(frozen):
            raise ValueError("the independent historical citation changed")
        try:
            projector.deliver(early)
        except Refused:
            pass
        else:
            raise ValueError("delayed sample redrew a superseded citation")

        vats.expect(poll(2), "absent")
        draw(net, projector, 0)
        vats.publish(mesh, vats.LENS, 1, vats.LENS_SECOND, [[vats.LENS_METHOD, 41, 100]])
        final = vats.expect(poll(2), "ready", value=100)
        patches.extend(draw(net, projector, 2))
        if net.value("citation") != tuple(final["observations"][2]) or patches != [
                {"view": "panel", "value": "Lens reading 90"},
                {"view": "panel", "value": None},
                {"view": "panel", "value": "Lens reading 100"}]:
            raise ValueError(f"unexpected renderer trace: {patches}")

        before_carry = net.snapshot()
        mesh.carry_membrane(vats.SCREEN, vats.BRANCH, 220, vats.LAB, vats.COPY)
        prior, prior_route = projector.capture(), net.route("citation")
        carried = attach(net, mesh, vats.LAB, vats.COPY)
        try:
            carried.deliver(prior)
        except Refused:
            pass
        else:
            raise ValueError("carried branch admitted a sample from its parent")
        # Model an old, already in-flight delivery after reattachment. Even a
        # numerically newer cursor cannot clear the new subscription.
        draw(net, carried, 3)
        net.reply(prior_route, prior.revision + 100, None)
        net.advance()
        if net.value("citation") != tuple(final["observations"][2]):
            raise ValueError("a stale route cleared the copied screenshot")
        resume_with_pending(mesh, before_carry, admission)
    return {"patches": patches, "cited_row": list(net.value("citation")),
            "carried_branch": vats.COPY, "proposal": net.value("proposal")}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
