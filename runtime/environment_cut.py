"""Read typed observations from immutable, receiver-selected vat publications."""
from types import MappingProxyType

from .environment_queries import LeafAnswer
from .operation_program import decode_value, encode_value
from .vat import Refused


class TableQueryCut:
    """Each admitted (query, argument) names one table root and method.

    Pins are fixed for this evaluation. Withholding a pin parks the consumer.
    This trusted-cluster adapter reads a singleton published table at that root.
    """

    def __init__(self, network, pins, publication):
        self.network = network
        self.publication = publication
        selected = {}
        for (name, arg), target in pins.items():
            key = network.address(name, arg)
            if (name not in network.leaves or not isinstance(target, (tuple, list)) or len(target) != 3
                    or any(type(n) is not int or n < 0 for n in target)):
                raise Refused("a query pin requires a primitive and a vat, table root and method")
            selected[key] = tuple(target)
        self.pins = MappingProxyType(selected)
        self.reads = []

    def __call__(self, name, argument):
        self.reads.append((name, argument))
        pin = self.pins.get((name, argument))
        if pin is None:
            return None
        world, root, method = pin
        table = self.publication(world, root)
        source, target = self.network.signatures[name]
        key = [method, encode_value(source, argument)]
        if (not isinstance(table, dict) or table.get("kind") != "table"
                or len(table["entries"]) != 1 or table["entries"][0][:2] != key):
            raise Refused("pinned publication differs from the expected singleton query")
        return LeafAnswer(decode_value(target, table["entries"][0][2]), pin)


class VatQueryCut(TableQueryCut):
    def __init__(self, network, mesh, pins):
        def publication(world, root):
            return mesh.invoke(world, {"op": "root-info", "root": root})
        super().__init__(network, pins, publication)
