"""Source observation of the ordered, addressed reductions in an admitted publication."""
from calculus.notation import nat
from .capsule_store import digest
from .environment_queries import LeafAnswer
from .vat import Refused


PAIR = ("Pair", "Nat", "Nat")
OPTION = ("Pair", "Bool", "Nat")
SHAPE = ("Pair", "Bool", PAIR)
SIGNATURES = {"trace-count": ("Nat", "Nat"), "trace-step": ("Nat", SHAPE),
              "trace-child": (PAIR, OPTION), "trace-residual": (PAIR, OPTION)}


def read(state, selection, component, argument):
    """Expose bounded projections without turning any step into an incoming ticket."""
    steps = state["publication"]["steps"]
    if component == "trace-count":
        if nat(argument) != 0:
            raise Refused("trace-count takes the singleton argument zero")
        value = len(steps)
    elif component == "trace-step":
        index = nat(argument)
        value = ((True, (len(steps[index]["occurrence"]), len(steps[index]["intermediate"])))
                 if index < len(steps) else (False, (0, 0)))
    else:
        index, position = map(nat, argument)
        field = "occurrence" if component == "trace-child" else "intermediate"
        words = steps[index][field] if index < len(steps) else ()
        value = (True, words[position]) if position < len(words) else (False, 0)
    # Paying a later callback does not alter a witnessed reduction of the source.
    origin = (int.from_bytes(b"liml/key-trace/1", "big"), state["publication"]["world"],
              state["publication"]["root"], int(digest(selection), 16), int(digest(state["owner"]), 16),
              tuple(SIGNATURES).index(component))
    return LeafAnswer(value, origin)
