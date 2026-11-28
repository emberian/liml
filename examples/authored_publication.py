"""Publish a method to a second vat, which uses it directly and from inside its own handler."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from calculus.authored_client import compile_client
from calculus.authored_resident import BITS, WIRE, compile_words
from examples.scoped_operation import declaration, install, var
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.scoped_operations import OperationFabric


# These packets are also computed from intrinsic terms in the Cubical development.
PRODUCER = (0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 1, 0)


def client_words(packet):
    return (1, 0, 1, 0, 0, 0, 1, 4, int(packet), 0, 0, 2, 0, 1, 1, 0, 2, 1, 0, 1,
            1, 1, 2, 2, 0, 0, 0, 2, 1, 1, 0, 0, 1, 2, 1, 1)


def cluster(kernel):
    fabric = OperationFabric(kernel, authorize=lambda *_: True)
    issuer, consumer, service = (fabric.vat(n) for n in (11, 33, 22))
    decl = service.evaluate(declaration(WIRE, BITS))
    # The physical service answers each (destination, (kind, tag)) with (kind, tag).
    code = OperationProgram.compile({"q": WIRE}, {}, BITS, {"return": {"snd": var("q")}})
    wire = install(service, decl, "q", code, values={})
    return issuer, consumer, fabric.transfer(service, issuer, wire), fabric.transfer(service, consumer, wire)


def run(kernel, packet):
    issuer, consumer, wire, peer_wire = cluster(kernel)
    publication = compile_words(PRODUCER).publish(issuer, wire, False)
    offer = publication.offer.transfer(issuer, consumer)
    client = compile_client(client_words(packet), operations=1, arity=1)
    return publication, client.use(consumer, peer_wire, offer)


if __name__ == "__main__":
    kernel = NativeKernel(native_worker())
    for packet in (False, True):
        published, report = run(kernel, packet)
        local = report.calls[1]
        inherited, _ = local.children
        print(f"{'packet' if packet else 'scalar'} client at vat 33 returned {report.result}"
              f" at cut {report.world}. Its local handler called the published binding"
              f" at vat {inherited.binding.provider.vat}.")
