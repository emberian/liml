"""Reconstruct a Boolean reading on a presented clock using ordinary resident calls."""
from runtime.clock_port import METHODS
from runtime.operation_program import OperationProgram


def declaration(name, *, status="status", reading="reading", debt="debt", choose="choose"):
    """Return (consistent, truth), suspending on an unfilled independent class."""
    def var(key):
        return {"param": key}
    def call(op, arg, bind, body):
        return {"perform": {"op": op, "arg": arg, "bind": bind, "then": body}}
    def decided(b):
        return {"return": {"pair": [True, b]}}
    position = var("position")
    bit = {"if": [{"eq": [var("b"), 0]}, decided(False),
                  {"if": [{"eq": [var("b"), 1]}, decided(True), {"return": {"pair": [False, False]}}]}]}
    buy = call(debt, position, "address", call(choose, var("address"), "b", bit))
    read = call(reading, position, "known", {"if": [{"fst": var("known")}, decided({"snd": var("known")}), buy]})
    body = call(status, 0, "status", {"if": [{"eq": [var("status"), 0]}, read, {"return": {"pair": [False, False]}}]})
    inputs = {status: METHODS["status"], reading: METHODS["reading"], debt: METHODS["debt"],
              choose: (METHODS["debt"][1], "Nat")}
    program = OperationProgram.compile({"position": "Nat"}, inputs, ("Pair", "Bool", "Bool"), body)
    return [name, program.source()]
