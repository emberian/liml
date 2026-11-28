"""A receiver-granted historical result of one completed, locally sealed query."""
from calculus.notation import fields, nat
from .capsule_store import digest
from .environment_queries import LeafAnswer, QueryNetwork
from .language import decimal_text
from .recursive_environment import RecursiveEnvironment
from .vat import Refused


# Origin words are inspectable by authorized proof-reading programs.
# The immutable root identifies the seal, and its ticket identifies the producing turn.
HISTORICAL = int.from_bytes(b"LIML.history/1", "big")


def open_seal(store, world, root):
    seal = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if (not isinstance(seal, dict) or seal.get("kind") != "environment-query"
            or seal.get("world") != world or seal.get("root") != root):
        raise Refused("historical result requires its immutable local query seal")
    archive, ticket = seal["archive"], seal["ticket"]
    if (ticket["world"] != world or ticket["branch"] != seal["branch"]
            or ticket["image"] != digest(archive)):
        raise Refused("historical query ticket does not identify its sealed image")
    if archive["format"] == "environment-query/1":
        producer = QueryNetwork.from_source(store.kernel, archive["source"])
    elif archive["format"] == "recursive-environment/1":
        producer = RecursiveEnvironment(store.kernel, seal["source"])
    else:
        raise Refused("unknown historical query image format")
    # Reconstruct the original lexical controls, typed value and proof at the
    # immutable cut. Current primitive authority belongs to the receiving run.
    return seal, producer, producer.open(archive)


def _reconstruct(store, world, root):
    seal, producer, image = open_seal(store, world, root)
    ticket = seal["ticket"]
    statement, proof = image.root_citations
    if proof is None:
        raise Refused("a pending historical query has no completed root proof")
    name, argument = image.root
    origin = (world, root, HISTORICAL, ticket["branch"], ticket["revision"], statement, proof)
    return producer.signatures[name], argument, proof, LeafAnswer(image.value, origin)


def bind(store, graph, row, cache):
    fields(row, ["query", "historical"])
    alias = row["query"]
    pin = fields(row["historical"], ["world", "root", "proof"])
    world, root, proof = (nat(pin[k]) for k in ("world", "root", "proof"))
    if not isinstance(alias, str) or alias not in graph.leaves or world != store.world:
        raise Refused("a historical binding requires a declared primitive and a local issuer")

    def read(argument):
        key = world, root
        if key not in cache:
            cache[key] = _reconstruct(store, world, root)
        signature, sealed_arg, certified, answer = cache[key]
        if certified != proof:
            raise Refused("historical pin does not name the completed root proof")
        if signature != graph.signatures[alias]:
            raise Refused("historical query has a different argument or result type")
        return answer if argument == sealed_arg else None

    return alias, read
