"""Connect a parked scoped return to a graph signal and an addressed control inlet."""

from weakref import WeakKeyDictionary, WeakValueDictionary

from . import scoped_interaction_protocol as protocol
from .interaction_net import identifier, natural
from .scoped_family import family_type
from .vat import Refused


# Graph snapshots contain typed ports and cursors. Only actively attached
# receiver objects in this process may dispatch owner mutations.
_INLETS = WeakKeyDictionary()


class ScopedInteraction:
    """One owner-approved view and one revocable event subscription.

    Reattachment to a restored graph requires fresh receiver authority and an
    explicit edition catalog. It rebinds the inlet, invalidating queued events
    for the captured route. The owner store remains authoritative for every CAS.
    """

    def __init__(self, mesh, net, world, branch, *, name, authorize, editions=(), restored=False):
        if not natural(world) or not natural(branch) or not identifier(name) or not callable(authorize):
            raise Refused("a scoped interface needs an owner, branch, port name and receiver grant")
        self.mesh, self.net = mesh, net
        self.world, self.branch = world, branch
        self._authorize = authorize
        self._deferred = []
        self._completed = []
        entries = editions.items() if isinstance(editions, dict) else editions
        self._editions = tuple((key, family_type(expr)) for key, expr in entries)
        if (any(not natural(key) for key, _ in self._editions) or
                len({key for key, _ in self._editions}) != len(self._editions)):
            raise Refused("edition names must be distinct naturals")
        self.view, self.controls, self._inlet = name + "/view", name + "/controls", name + "/act"
        if restored:
            if (net.protocol(self.view) != ("words", "signal") or
                    net.protocol(self.controls) != ("words", "event") or
                    net.protocol(self._inlet) != ("words", "event")):
                raise Refused("restored scoped interface has a different graph protocol")
            net.publish(self.view, None)
        else:
            net.source(self.view, "words")
            net.source(self.controls, "words", mode="event")
            net.node(self._inlet, "react", kind="words")
        self.bind(self.controls)
        _INLETS.setdefault(net, WeakValueDictionary())[self._inlet] = self

    @property
    def route(self):
        return self._route

    def bind(self, provider):
        """Issue a fresh control subscription. Refresh to publish its owner offer."""
        self._route = self.net.connect(provider, self._inlet)
        self._issued = None
        return self._route

    def capture(self):
        """Read the projected handle from the owner's replay-checked image."""
        observation = self.mesh.invoke(self.world, {"op": "reopen-scoped", "branch": self.branch, "residual": True})
        if "residual" not in observation:
            raise Refused("the owner did not judge the current residual")
        ticket = observation["ticket"]
        if (not natural(ticket["world"]) or not natural(ticket["branch"]) or
                ticket["world"] != self.world or ticket["branch"] != self.branch):
            raise Refused("scoped view came from another owner or branch")
        return protocol.capture(observation, self._editions)

    def refresh(self):
        offer = self.capture()
        self.net.publish(self.view, offer.words() if offer is not None else None)
        self._issued = offer
        return offer

    def _act(self, event):
        current = self.capture()
        if current is None or self._issued is None or current != self._issued:
            raise Refused("the published scoped return differs from the current owner cut")
        selected = protocol.resolve(current, event.value)
        if isinstance(selected, protocol.RequestSite):
            action = "request"
        elif isinstance(selected, protocol.AdoptEdition):
            action = "adopt"
        elif isinstance(selected, protocol.Resume):
            action = "resume"
        else:
            raise Refused("unknown scoped return control")
        if self._authorize(action, event.route, current, selected) is not True:
            raise Refused("the receiving vat refused this routed scoped action")
        if (self.net.route(self._inlet) != event.route or self._route != event.route or
                self.net._permit(event.route) is not True):
            raise Refused("the control subscription is no longer admitted")
        if action == "request":
            fact = list(current.fact(selected.case_id))
            ticket = self.mesh.send_scoped_ground(self.world, self.branch, current.ticket, fact)
            return {"status": "requested", "action": action, "ticket": ticket}
        req = {"op": "step-scoped", "branch": self.branch, "ticket": current.ticket}
        if action == "adopt":
            req["edition"] = current.edition(selected.name)
        return {"status": "stepped", "action": action, "result": self.mesh.invoke(self.world, req)}

    def advance(self):
        """Drain a graph with this single scoped control inlet."""
        return advance_scoped(self)


def advance_scoped(*adapters):
    """Drain one turn for cooperating inlets, preserving their shared FIFO order."""
    if not adapters:
        raise Refused("a scoped turn requires a control inlet")
    net = adapters[0].net
    targets = {adapter.route: adapter for adapter in adapters}
    if len(targets) != len(adapters) or any(adapter.net is not net for adapter in adapters):
        raise Refused("a scoped turn requires distinct inlets of one graph")
    if set(adapters) != set(_INLETS.get(net, {}).values()):
        raise Refused("include every attached scoped inlet before advancing this graph")
    deliveries = []
    try:
        net.advance(delivered=deliveries)
    except Exception:
        # The graph can commit earlier input cursors and requeue its failing
        # tail. Keep that admitted prefix ordered before the next batch.
        for index, event in enumerate(deliveries):
            adapter = targets.get(event.route)
            if adapter is not None:
                adapter._deferred.append((net.turn, index, event))
        raise
    records = sorted(record for adapter in adapters for record in adapter._deferred)
    records.extend((net.turn, index, event) for index, event in enumerate(deliveries))
    for adapter in adapters:
        adapter._deferred.clear()
    for position, (turn, index, event) in enumerate(records):
        adapter = targets.get(event.route)
        if adapter is None or net.route(adapter._inlet) != event.route or adapter.route != event.route:
            continue
        try:
            outcome = adapter._act(event)
        except (ValueError, RuntimeError) as error:
            outcome = {"status": "refused", "error": str(error)}
        except Exception:
            # The inlet cursors already advanced for this entire graph turn.
            # Retry the interrupted occurrence against its pinned owner ticket,
            # followed by the remaining still-current inlets in original order.
            for record in records[position:]:
                target = targets.get(record[2].route)
                if target is not None:
                    target._deferred.append(record)
            raise
        adapter._completed.append((turn, index, dict(outcome, route=event.route, cursor=event.cursor)))
    completed = sorted(record for adapter in adapters for record in adapter._completed)
    for adapter in adapters:
        adapter._completed.clear()
    return tuple(outcome for _, _, outcome in completed)
