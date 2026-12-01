"""Conservative extensions of an immutable causal history.

The publisher separately checks event schemas, edge endpoints and acyclicity.
Here event identity is its id and equality of payloads is structural. Edges
denote a relation, so their serialization order has no causal significance.
"""


def check_extension(old_events, old_edges, new_events, new_edges):
    """Reject a revision of an old event, edge or event's causal past."""
    old = {event["id"]: event for event in old_events}
    new = {event["id"]: event for event in new_events}
    if len(old) != len(old_events) or len(new) != len(new_events):
        raise ValueError("duplicate event id in history")
    for event_id, payload in old.items():
        if new.get(event_id) != payload:
            raise ValueError(f"extension removed or changed event {event_id}")

    previous = {tuple(edge) for edge in old_edges}
    incoming = {(parent, child) for parent, child in new_edges if child in old}
    if incoming != previous:
        raise ValueError("extension changed the causal past of an old event")


def is_descendant(current, proposed, parent_of):
    """Follow immutable parent roots; a common ancestor alone is insufficient."""
    seen = set()
    while proposed != current:
        if proposed is None or proposed in seen:
            return False
        seen.add(proposed)
        proposed = parent_of(proposed)
    return True


def prior_ranks(events, ranks):
    """Retained events inherit their accepted rank. Newborns start at base time."""
    previous = dict(ranks)
    return {event["id"]: previous.get(event["id"], event["time"]) for event in events}
