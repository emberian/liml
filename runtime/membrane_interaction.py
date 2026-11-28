"""Project a receiving vat's membrane cut into typed InteractionNet inputs.

The graph declares a dedicated source for each selector. Bind a citation row
as `words` or the ready result as `nat`. The vat remains the sole source of
revisions for those routes. Call refresh on the graph's event loop and advance
the net as usual. Queued observations have the cut at which they were read.
"""

from dataclasses import dataclass

from .interaction_net import Route, natural, payload
from .language import decimal_text
from .vat import Refused


def signal_name(world, branch, selector):
    """A source name includes the receiving branch and observed component."""
    if not natural(world) or not natural(branch):
        raise Refused("membrane world and branch must be natural numbers")
    if selector == "value":
        face = "value"
    elif natural(selector):
        face = "row/" + decimal_text(selector)
    else:
        raise Refused("select 'value' or a zero-based observation index")
    return f"membrane/{decimal_text(world)}/{decimal_text(branch)}/{face}"


@dataclass(frozen=True)
class MembraneSample:
    world: int
    branch: int
    revision: int
    # Preserve each exact receiver binding, including its graph epoch.
    readings: tuple[tuple[Route, int | tuple[int, ...] | None], ...]


class MembraneProjector:
    """Read one membrane once per poll and patch its declared subscriptions."""

    def __init__(self, mesh, net, world, branch, bindings):
        self.mesh, self.net = mesh, net
        self.world, self.branch = world, branch
        self.bindings = tuple(bindings.items())
        if not self.bindings:
            raise Refused("a membrane projector requires at least one bound input")
        for route, selector in self.bindings:
            if not isinstance(route, Route) or route.provider != signal_name(world, branch, selector):
                raise Refused("route does not name this branch and membrane selector")
            self._check_route(route)
            if net.kind(route.provider) != ("nat" if selector == "value" else "words"):
                raise Refused("membrane source has the wrong signal type")
        self._queued = {}
        self._latest = None

    def _check_route(self, route):
        if self.net.route(route.sink, route.slot) != route:
            raise Refused("membrane projection route has been replaced")

    def capture(self):
        for route, _ in self.bindings:
            self._check_route(route)
        view = self.mesh.invoke(self.world, {"op": "membrane-view", "branch": self.branch})
        revision, status, observations = view["revision"], view["status"], view["observations"]
        if not natural(revision) or status not in (
                "ready", "awaiting-channel", "absent", "hole", "frozen-mismatch"):
            raise Refused("invalid membrane view")
        readings = []
        for route, selector in self.bindings:
            if selector == "value":
                value = view["value"] if status == "ready" else None
                if status == "ready" and not natural(value):
                    raise Refused("ready membrane returned an invalid result")
            else:
                if selector >= len(observations):
                    raise Refused("row selector exceeds the membrane telescope")
                value = payload("words", observations[selector])
                if value is not None and len(value) != 8:
                    raise Refused("a cited membrane row must contain eight words")
            readings.append((route, value))
        return MembraneSample(self.world, self.branch, revision, tuple(readings))

    def _enqueue(self, sample):
        if self._latest and (sample.revision < self._latest.revision or
                             sample.revision == self._latest.revision and sample != self._latest):
            raise Refused("membrane source reused or rewound its revision")
        changed = []
        for route, value in sample.readings:
            cursor, current = self.net.reading(route.sink, route.slot)
            if cursor is not None:
                if cursor > sample.revision or cursor == sample.revision and current != value:
                    raise Refused("graph input already consumed a conflicting membrane revision")
            # An enqueued change may still supersede the acknowledged value.
            # After advance, consult the receiver again: a revoked grant may
            # have dropped the whole preceding delivery.
            pending = self._queued.get(route)
            if pending and pending[0] == self.net.turn:
                differs = pending[1] != value
            else:
                differs = cursor is None or current != value
            if differs:
                changed.append((route, value))
        for route, value in changed:
            self.net.reply(route, sample.revision, value)
            self._queued[route] = (self.net.turn, value)
        self._latest = sample
        return len(changed)

    def refresh(self):
        """Queue changed readings from one owner view. Return the number queued."""
        return self._enqueue(self.capture())

    def deliver(self, sample):
        """Recheck a delayed sample against the current vat and graph binding."""
        if (not isinstance(sample, MembraneSample) or
                (sample.world, sample.branch) != (self.world, self.branch)):
            raise Refused("membrane sample belongs to another receiving branch")
        current = self.capture()
        if sample != current:
            raise Refused("membrane sample differs from the current cut or binding")
        return self._enqueue(current)
