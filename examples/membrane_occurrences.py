"""Replay a lens's equal readings, address invalidation and withdrawal from a saved vat."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionNetBackend import CheckedRouting
from examples import membrane_vats as vats
from runtime import json_words
from runtime.interaction_net import InteractionNet
from runtime.membrane_occurrences import MembraneOccurrences, occurrence_name
from runtime.mesh import Mesh


LENS_INDEX = 2


def record(directory):
    """The receiving branch consumes publications while the event reader is offline."""
    vats.prepare(directory)
    with Mesh(vats.members(directory, (vats.SCREEN, vats.LAB))) as mesh:
        def poll(index):
            return mesh.poll_membrane(vats.SCREEN, vats.BRANCH, index)

        poll(1)
        vats.bind_lens(mesh)
        start = vats.expect(poll(LENS_INDEX), "ready", value=90)["revision"]
        trace = []
        for generation, root in ((1, 215), (2, 216)):
            vats.publish(mesh, vats.LENS, generation, root, [[vats.LENS_METHOD, 40, 90]])
            receipt = vats.expect(poll(LENS_INDEX), "ready", value=90)
            trace.append((receipt["revision"], (0, LENS_INDEX, 90)))

        # A new selector invalidates the old lens. The following channel
        # poll separately observes that the replacement address has no row.
        vats.publish(mesh, vats.SELECT, 1, vats.SELECT_SECOND, [[vats.SELECT_METHOD, vats.KEY, 41]])
        redirect = vats.expect(poll(1), "awaiting-channel")
        trace.append((redirect["revision"], (3, 1)))
        absent = vats.expect(poll(LENS_INDEX), "absent")
        trace.append((absent["revision"], (1, LENS_INDEX)))
        mesh.carry_membrane(vats.SCREEN, vats.BRANCH, 220, vats.LAB, vats.COPY)
    return start, trace


def install(net, after):
    name = occurrence_name(vats.SCREEN, vats.BRANCH, LENS_INDEX, after=after, field="answer")
    return net.connect(net.source(name, "words", mode="event"), "count")


def watch(mesh, net, after):
    return MembraneOccurrences(mesh, net, vats.SCREEN, vats.BRANCH, LENS_INDEX, net.route("count"),
                               after=after, field="answer")


def queued(reader, revision, limit=1):
    return vats.expect(reader.pump(limit=limit), "queued", revision=revision)


def consume(net, expected, count):
    net.advance()
    received = net.reading("count")
    if received != expected or net.value("count") != count:
        raise ValueError(f"expected occurrence {count} at {expected}, received {received}")
    return received


def run(directory, admission=None):
    if admission is None:
        with CheckedRouting() as checked:
            return run(directory, checked)
    start, trace = record(directory)
    # Historical replay uses only the receiving vat's durable journal.
    with Mesh(vats.members(directory, (vats.SCREEN,))) as mesh:
        net = InteractionNet(lambda _: False, origin="lens-screen", admission=admission)
        net.node("count", "count", kind="words")
        install(net, start)
        reader = watch(mesh, net, start)
        first, *following = trace
        queued(reader, first[0], limit=len(trace))
        if net.pending() != 1:
            raise ValueError("queued a later occurrence before the first acknowledgement")
        net.advance()
        if net.reading("count") != (None, None) or net.value("count") != 0:
            raise ValueError("a denied occurrence advanced the consumer")
        queued(reader, first[0])
        saved = net.snapshot()

        # The denied value has been reoffered. Its retry is already queued
        # in the saved graph when this reader acquires a receiving grant.
        net = InteractionNet.resume(saved, lambda _: True, admission=admission)
        reader = watch(mesh, net, start)
        vats.expect(reader.pump(limit=1), "pending")
        if net.pending() != 1:
            raise ValueError("restoring the subscription duplicated its pending occurrence")
        observed = [consume(net, first, 1)]
        for count, expected in enumerate(following, start=2):
            queued(reader, expected[0])
            observed.append(consume(net, expected, count))
        vats.expect(reader.pump(limit=1), "caught-up")

        # Attach a new subscription to the sealed branch, starting after the
        # second identical reading. The graph gives this binding a fresh epoch.
        previous = net.route("count")
        replay_after = trace[1][0]
        rebound = install(net, replay_after)
        if rebound.epoch <= previous.epoch:
            raise ValueError("event reattachment reused the previous binding epoch")
        replay = watch(mesh, net, replay_after)
        net.reply(previous, trace[-1][0] + 100, (0, LENS_INDEX, 404))
        replayed = []
        for count, expected in enumerate(trace[2:], start=len(trace) + 1):
            queued(replay, expected[0])
            replayed.append(consume(net, expected, count))
        vats.expect(replay.pump(limit=1), "caught-up")
    return {"start_revision": start, "denied_then_retried": first[0],
            "accepted": [describe(revision, event) for revision, event in observed],
            "replayed_after": replay_after, "replayed_revisions": [revision for revision, _ in replayed]}


def describe(revision, event):
    tag, binder, *answer = event
    return {"revision": revision, "cause": ("observe", "withdraw", "edit", "dependent change")[tag],
            "source_binder": binder, "answer": answer[0] if answer else None}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
