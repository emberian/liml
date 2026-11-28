"""Deliver a vat's retained membrane occurrences to an InteractionNet event port.

One pump reads at most one page and offers at most one event. Advance the
graph to admit it. Only an accepted input cursor acknowledges the occurrence.
The graph snapshot carries that cursor and any pending message. A new pump
on a restored graph may rescan unrelated revisions. It requires no saved
adapter state. The graph and the adapter share a serial dispatcher.

The dedicated provider is exclusive to its branch, binder, projection and
starting revision. To replay from a different revision, connect a fresh route.
The owner must retain the branch's event journal for the desired replay.
"""

from .interaction_net import Route, natural, payload
from .language import decimal_text
from .membrane_interaction import signal_name
from .vat import Refused


_TAG = {"observe": 0, "withdraw": 1, "edit": 2}
_DERIVED = 3


def occurrence_name(world, branch, index, field="row", *, after=0):
    if not natural(index) or not natural(after) or field not in ("row", "answer"):
        raise Refused("select a membrane binder, its row or answer, and a natural starting revision")
    return f"{signal_name(world, branch, index)}/events/{field}/after/{decimal_text(after)}"


def _row(reading):
    row = payload("words", reading)
    if row is not None and len(row) != 8:
        raise Refused("a membrane occurrence must cite an eight-word row")
    return row


def _project(event, index, field):
    """Return (tag, direct binder, *words), or no event for this binder."""
    cause, kind = event["index"], event["kind"]
    if not natural(cause) or kind not in _TAG:
        raise Refused("invalid membrane event")
    if cause == index:
        tag, row = _TAG[kind], _row(event["reading"])
    else:
        for change in event["changes"]:
            if change["index"] == index:
                tag, row = _DERIVED, _row(change["reading"])
                break
        else:
            return None
    # Repeated positive answers remain separate deliveries at their own
    # source revisions. Withdrawal is a positive event carrying no row words.
    words = () if row is None else row if field == "row" else row[-1:]
    return (tag, cause, *words)


class MembraneOccurrences:
    """A lossless, ordered binder subscription with receiver backpressure."""

    def __init__(self, mesh, net, world, branch, index, route, *, after=0, field="row"):
        provider = occurrence_name(world, branch, index, field, after=after)
        if not isinstance(route, Route) or route.provider != provider:
            raise Refused("event route differs from the requested membrane stream")
        if net.protocol(provider) != ("words", "event"):
            raise Refused("membrane occurrences need a words event source")
        self.mesh, self.net = mesh, net
        self.world, self.branch = world, branch
        self.route, self.index, self.field = route, index, field
        self._skipped = after
        self._check_route()

    def _check_route(self):
        if self.net.route(self.route.sink, self.route.slot) != self.route:
            raise Refused("membrane event route has been replaced")

    def pump(self, limit=64):
        """Read a bounded page and return queued, pending, scanned, or caught-up."""
        if not natural(limit) or limit == 0:
            raise Refused("membrane event page needs a positive limit")
        self._check_route()
        cursor = self.net.cursor(self.route.sink, self.route.slot)
        after = self._skipped if cursor is None else max(self._skipped, cursor)
        page = self.mesh.invoke(self.world, {"op": "membrane-events", "branch": self.branch,
                                             "after": after, "limit": limit})
        head, through, events = page["head"], page["through"], page["events"]
        if ((page["world"], page["branch"], page["after"]) != (self.world, self.branch, after)
                or not natural(head) or not natural(through) or head < after
                or through != min(head, after + limit) or not isinstance(events, list)
                or len(events) != through - after):
            raise Refused("invalid membrane event page for this cursor")
        next_event = None
        for revision, event in enumerate(events, after + 1):
            if not natural(event["revision"]) or event["revision"] != revision:
                raise Refused("membrane event page has a missing or reordered revision")
            if next_event is None:
                value = _project(event, self.index, self.field)
                if value is not None:
                    next_event = revision, value
        self._check_route()
        pending = self.net.pending_readings([self.route]).get(self.route)
        if next_event is None:
            if pending is not None and pending[0] <= through:
                raise Refused("graph has an occurrence absent from the branch journal")
            self._skipped = through
            return dict(status="caught-up" if through == head else "scanned", revision=through, head=head)

        revision, value = next_event
        # The skipped prefix ends immediately before this event. An offer,
        # including one already in a restored FIFO, never advances past it.
        self._skipped = revision - 1
        if pending is not None:
            if pending != next_event:
                raise Refused("graph already holds a different or later membrane occurrence")
            return dict(status="pending", revision=revision, head=head)
        self.net.reply(self.route, revision, value)
        return dict(status="queued", revision=revision, head=head)
