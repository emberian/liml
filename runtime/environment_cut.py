"""Read typed observations from immutable, receiver-selected vat publications."""
from .environment_queries import LeafAnswer
from .operation_program import decode_value, encode_value
from .vat import Refused


class VatQueryCut:
    """Each admitted (query, argument) names one table root and method.

    Pins are fixed for this evaluation. Withholding a pin parks the consumer.
    This trusted-cluster adapter reads a singleton published table at that root.
    """

    def __init__(self, network, mesh, pins):
        self.network = network
        self.mesh = mesh
        self.pins = {}
        for (name, arg), target in pins.items():
            key = network.address(name, arg)
            if name not in network.leaves or len(target) != 3 or any(type(n) is not int or n < 0 for n in target):
                raise Refused("a query pin requires a primitive and a vat, table root and method")
            self.pins[key] = tuple(target)
        self.reads = []

    def __call__(self, name, argument):
        self.reads.append((name, argument))
        pin = self.pins.get((name, argument))
        if pin is None:
            return None
        world, root, method = pin
        table = self.mesh.invoke(world, {"op": "root-info", "root": root})
        source, target = self.network.signatures[name]
        key = [method, encode_value(source, argument)]
        if (not isinstance(table, dict) or table.get("kind") != "table"
                or len(table["entries"]) != 1 or table["entries"][0][:2] != key):
            raise Refused("pinned publication differs from the expected singleton query")
        return LeafAnswer(decode_value(target, table["entries"][0][2]), pin)
