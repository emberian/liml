"""Read a live local query at one typed address of a consuming environment."""
from calculus.notation import fields, nat
from . import environment_store
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .language import decimal_text
from .operation_program import freeze_value, value_type
from .vat import AvailableRead, ExpiredCut, Refused


TAG = int.from_bytes(b"liml/environment-signal/1", "big")


def _argument_type(argument):
    # At the closed Nat/Bool/product boundary a value has a unique carrier.
    if type(argument) is bool:
        return "Bool"
    if type(argument) is int:
        nat(argument)
        return "Nat"
    left, right = argument
    return ["Pair", _argument_type(left), _argument_type(right)]


def _pin_of(store, state):
    descriptor = environment_store.descriptor(store, state)
    return {"world": store.world, "branch": state["ticket"]["branch"], "descriptor": descriptor,
            "argument_type": _argument_type(descriptor["call"][1])}


def _load(store, branch):
    state = environment_store._state(store, decimal_text(branch))
    if state is None:
        raise ExpiredCut("the signal producer is unavailable")
    return state


def pin(store, branch):
    """Issue a descriptor pin under the caller's local read transaction."""
    state = _load(store, nat(branch))
    environment_store.confirm_cut(store, state)
    return _pin_of(store, state)


def _observe(store, spec, state):
    if packed(spec) != packed(_pin_of(store, state)):
        raise ExpiredCut("the signal producer changed its source, root call, or interpretation")
    result = state["result"]
    if result["status"] == "pending":
        return None
    return LeafAnswer(result["value"], (TAG, store.world, spec["branch"], int(digest(spec), 16),
                                      result["statement"], result["proof"]))


def bind_exact(store, graph, row, cache):
    """Map one consumer address to one pinned root. All other addresses keep their own cuts."""
    fields(row, ["query", "argument", "signal"])
    address = graph.address(row["query"], row["argument"])
    spec = fields(row["signal"], ["world", "branch", "descriptor", "argument_type"])
    contract = fields(spec["descriptor"], ["source", "call", "result_type", "binding_generation"])
    branch = nat(spec["branch"])
    if nat(spec["world"]) != store.world or address[0] not in graph.leaves:
        raise Refused("a signal needs a local producer and a declared receiving primitive")
    if graph.signatures[address[0]][1] != value_type(contract["result_type"]):
        raise Refused("the signal result type differs from the receiving primitive")
    call = contract["call"]
    if not isinstance(call, (tuple, list)) or len(call) != 2 or not isinstance(call[0], str):
        raise Refused("the signal pin must name the producer's typed root call")
    freeze_value(value_type(spec["argument_type"]), call[1])
    nat(contract["binding_generation"])

    def read(argument):
        if graph.address(address[0], argument) != address:
            raise Refused("signal read outside its declared receiving address")
        if branch not in cache:
            cache[branch] = _load(store, branch)
        return _observe(store, spec, cache[branch])

    return address, read


def _edges(state):
    signals = {(row["query"], packed(row["argument"])): row["signal"] for row in state["cut"]
               if isinstance(row, dict) and "signal" in row}
    if not signals:
        return
    prefix = "p:" if "recursive_source" in state else ""
    nodes = {(n["name"], packed(n["input"])): n for n in state["archive"]["nodes"]}
    for name, arg in state["result"]["reads"]:
        key = name, packed(arg)
        if key in signals:
            yield signals[key], nodes[(prefix + name, key[1])]


def confirm_cut(store, state, confirm_local):
    """Validate the candidate and its reached producer DAG in the caller's snapshot.

    The root can be a yet-uncommitted renewal. Back edges must meet that new
    root, even when the database still contains its former acyclic definition.
    Identical current producers shared by several branches are checked once.
    Every edge independently checks the conclusion and the proof that funded it.
    """
    root = state["ticket"]["branch"]
    states = {root: state}
    active, complete = {root}, set()
    confirm_local(store, state)
    stack = [(root, _edges(state))]
    while stack:
        branch, edges = stack[-1]
        edge = next(edges, None)
        if edge is None:
            stack.pop()
            active.remove(branch)
            complete.add(branch)
            continue
        spec, node = edge
        producer = spec["branch"]
        if producer in active:
            raise ExpiredCut("cycle among reached environment signals")
        if producer not in states:
            states[producer] = _load(store, producer)
        supplied = states[producer]
        answer = _observe(store, spec, supplied)
        now = None if answer is None else [answer.value, answer.origin]
        seen = None if node["value"] is None else [node["value"], node.get("origin")]
        if seen is None and now is not None:
            raise AvailableRead(states[branch]["ticket"])
        if packed(now) != packed(seen):
            raise ExpiredCut("the signal evidence changed since this dependent query was observed")
        if producer not in complete:
            confirm_local(store, supplied)
            active.add(producer)
            stack.append((producer, _edges(supplied)))
