"""Find the first public trace value distinguishing two current source selections."""
from calculus.notation import fields
from . import generative_trace
from .capsule_store import packed
from .vat import Refused


def _source(publication):
    # Values, receiving capture, clock extensions and issuer identity belong to
    # the run. The annotated source checker receives exactly these three fields.
    authored = publication["source"]
    return packed([publication["manifest"]["source"], authored["spine"], authored["declarations"], authored["frame"]])


def compare(store, left, right):
    from .generative_vat import _bound, _selection

    def open_view(binding):
        fields(binding, ["world", "branch"], ["ticket", "selection"])
        branch, state = _bound(store, {**binding, "component": "trace-count"})
        return state, _selection(store, branch, state)

    # Both selectors are authorized and observed in the same receiver cut.
    with store.transaction(read=True):
        a, b = open_view(left), open_view(right)
        if _source(a[0]["publication"]) != _source(b[0]["publication"]):
            raise Refused("trace comparison requires the same authored source and source checker")

        def inspect(component, argument):
            x = generative_trace.read(*a, component, argument)
            y = generative_trace.read(*b, component, argument)
            difference = None
            if x.value != y.value:
                difference = {"component": component, "argument": argument,
                              "left": {"value": x.value, "origin": x.origin},
                              "right": {"value": y.value, "origin": y.origin}}
            return x.value, difference

        count, difference = inspect("trace-count", 0)
        if difference is None:
            for row in range(count):
                column = 0
                while True:
                    (present, _), difference = inspect("trace-child", (row, column))
                    if difference or not present:
                        break
                    column += 1
                if difference:
                    break
        return {"same_authored_history": difference is None, "first_difference": difference,
                "left_selection": a[1], "right_selection": b[1]}
