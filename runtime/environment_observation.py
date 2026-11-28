"""Interpret one verified finite change of view as typed methods of a query environment.

The receiving cut names each method it offers. An out-of-range index is a
proved end of this finite list. Withdrawing the method parks its caller.
"""
from calculus.notation import fields, nat
from .capsule_store import digest
from .environment_queries import LeafAnswer
from .vat import Refused


OPTION = ("Pair", "Bool", "Nat")
PAIR = ("Pair", "Nat", "Nat")
LISTS = ("before", "after", "before-alternative", "after-alternative", "shared", "added", "lost")
LIFTS = ("lift", "pull")
COMPONENTS = LISTS + LIFTS


def _at(values, index):
    return (True, values[index]) if index < len(values) else (False, 0)


def _value(item, component, argument):
    old, new = item["old_pairs"], item["new_pairs"]
    if component in LIFTS:
        source, dest = (old, new) if component == "lift" else (new, old)
        position, choice = argument
        if position >= len(source):
            return False, 0
        seen = source[position][1]
        return _at([i for i, (_, output) in enumerate(dest) if output == seen], choice)
    if component in ("added", "lost"):
        return _at(item["certificate"][component], argument)
    if component == "shared":
        held = {output for _, output in old}
        values = list(dict.fromkeys(output for _, output in new if output in held))
    else:
        rows = old if component.startswith("before") else new
        col = 0 if component.endswith("-alternative") else 1
        values = [row[col] for row in rows]
    return _at(values, argument)


def bind(store, graph, row, cache):
    fields(row, ["query", "observation"])
    name = row["query"]
    spec = fields(row["observation"], ["publication", "seal", "component"])
    component = spec["component"]
    if not isinstance(name, str) or component not in COMPONENTS or name not in graph.leaves:
        raise Refused("unknown observed-fiber primitive or projection")
    expected = (PAIR if component in LIFTS else "Nat", OPTION)
    if graph.signatures[name] != expected:
        raise Refused("observed-fiber primitive has the wrong argument or reply type")
    seal = fields(spec["seal"], ["world", "branch", "root"])
    pin = tuple(nat(seal[k]) for k in ("world", "branch", "root"))
    item = spec["publication"]
    key = (pin, digest(item))

    def read(argument):
        # Pin and replay only a reached primitive. The cache belongs to this
        # one repair and includes the supplied bytes as well as the seal.
        if key not in cache:
            from . import scoped_observation
            cache[key] = scoped_observation.verify_publication(store, {
                "op": "verify-scoped-observation", "observation": item, "seal": seal})
        origin = (*pin, item["issuer"]["root"], COMPONENTS.index(component), int(cache[key], 16))
        return LeafAnswer(_value(item, component, argument), origin)

    return name, read
