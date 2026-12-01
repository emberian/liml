"""A finite, addressed common-witness judgment for one resident observation.

The scope contains the checked grading and cut, including events outside the
anchor's class. The separate cases are the premises of the finite proof.
All variable-width sequences are length-prefixed on the native wire.
"""
if __package__:
    from . import foliation
else:
    import foliation


def make_claim(kernel, world, branch, anchor, view, dag):
    ranks = view["ranks"]
    events = dag["events"]
    selected = foliation.clock_class(kernel, anchor, view["view"], view["level"],
                                     view["group"], ranks, dag["edges"], events)
    options = {event["id"]: event.get("accepts", []) for event in events}
    cases = [[row[0], options[row[0]].copy()] for row in selected]

    # An observer can change the partition without changing the visible IDs.
    # Keep the grading itself. The sealed root identifies the edge relation
    # and the publisher's immutable assignments of admissible alternatives.
    scope = [1, world, int(branch), anchor, view["history"], view["group"],
             view["level"], int(view["view"] == "leaf"), int(view["quantifier"] == "any"),
             len(ranks)]
    for event, rank in ranks:
        scope.extend((event, rank))
    for ids in (view["cut"], view["members"]):
        scope.extend((len(ids), *ids))
    return {"scope": scope, "cases": cases}


def scope_words(claim):
    """Commit the scope and each event's entire offer, including empty offers."""
    scope, cases = claim["scope"], claim["cases"]
    words = [len(scope), *scope, len(cases)]
    for event, alternatives in cases:
        words.extend((event, len(alternatives), *alternatives))
    return words
