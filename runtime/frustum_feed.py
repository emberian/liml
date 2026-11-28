"""An addressed publisher for a revisioned scene served to one receiving graph.

Each new subscription gets one authoritative baseline. Subsequent deliveries
are sparse edits. The owning scene can remain outside the graph and serve
several receivers independently, each with a different grant and address.
"""
from .vat import Refused


class FrustumFeed:
    def __init__(self, net, provider, scene):
        if net.protocol(provider) != ("words", "event"):
            raise Refused("a scene feed requires a dedicated words event provider")
        self.net = net
        self.provider = provider
        self.scene = scene
        self._sent = {}
        self._opening = {}
        self._first = True

    def _send(self, route, packet):
        # An external publisher can reconnect after the graph's acknowledgement
        # or an earlier send, including one pending in a restored screenshot.
        if route in self._sent:
            cursor = self._sent[route] + 1
        else:
            ack = self.net.cursor(route.sink, route.slot)
            pending = self.net.pending_readings([route]).get(route)
            cursor = max(-1 if ack is None else ack, -1 if pending is None else pending[0]) + 1
        self.net.reply(route, cursor, packet)
        self._sent[route] = cursor

    def synchronize(self):
        """Handle opens/closes. Also recover an already-open lease on first attachment."""
        for note in self.net.take_registrations(self.provider):
            if note.action == "close":
                self._sent.pop(note.route, None)
                self._opening.pop(note.route, None)
            else:
                self._opening[note.route] = None
        if self._first:
            self._opening.update(dict.fromkeys(self.net.active_registrations(self.provider)))
            self._first = False
        baseline = None
        opened = 0
        for route in tuple(self._opening):
            if self.net.recheck_interest(route.sink) == route:
                if baseline is None:
                    baseline = self.scene.baseline()
                self._send(route, baseline)
                opened += 1
            del self._opening[route]
        return opened

    def publish(self, splice):
        """Send one authority edit to previously registered consumers."""
        sent = 0
        for route in self._sent:
            if self.net.route(route.sink, route.slot) == route:
                self._send(route, splice)
                sent += 1
        return sent

    def repair(self, route):
        """Answer an explicit resynchronization request for the current registration."""
        if (route is None or route.provider != self.provider
                or self.net.recheck_interest(route.sink) != route):
            raise Refused("scene registration was retired")
        if route in self._sent:
            self._send(route, self.scene.baseline())
        # A newly opened route already has a baseline due at synchronize().
