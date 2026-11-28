"""A portable, turn-based graph of typed signals, event occurrences and incremental view patches.

Each input slot has one subscription. Its binding epoch, provider, origin,
cursor and stored payload live in this graph's liveStateWorker process, which
also holds the grant law and decides every delivery. This module names the
envelopes to attempt, in FIFO order, and runs the node functions on the
worker's answers. Each advance consumes one finite batch. Local outputs
invalidate only their direct subscribers; even feedback crosses the next-turn
barrier. Snapshots are trusted local state captures, not authority tokens or
independently certified computation proofs.
"""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import asdict, dataclass
import weakref

from cake.liveStateBackend import LiveState
from . import frustum_view, interaction_machine, json_words
from .vat import Refused


KINDS = {"text", "nat", "bool", "words", "port", "route"}


def natural(value):
    return type(value) is int and value >= 0


def identifier(value):
    return isinstance(value, str) and bool(value)


@dataclass(frozen=True)
class Route:
    provider: str
    sink: str
    slot: str
    epoch: int
    origin: str = "local"

    def __post_init__(self):
        if not all(identifier(s) for s in (self.provider, self.sink, self.slot, self.origin)):
            raise Refused("invalid route address")
        if not natural(self.epoch) or not self.epoch:
            raise Refused("a route needs a positive binding epoch")


def payload(kind, value):
    if value is None:
        return None
    if kind == "route" and isinstance(value, Route):
        return value
    if kind == "words" and isinstance(value, (list, tuple)) and all(map(natural, value)):
        return tuple(value)
    if ((kind == "text" and isinstance(value, str))
            or (kind == "port" and identifier(value))
            or (kind == "bool" and type(value) is bool)
            or (kind == "nat" and natural(value))):
        return value
    raise Refused(f"invalid {kind} signal value")


def signature(op, options):
    def protocol(kind, mode="signal"):
        if kind not in KINDS or mode not in ("signal", "event"):
            raise Refused("unknown payload kind or delivery mode")
        return kind, mode

    if op in ("source", "hold", "switch", "render", "count", "react"):
        default_mode = "event" if op in ("count", "react") else "signal"
        feed = protocol(options.get("kind", "text"), options.get("mode", default_mode))
        allowed = {"kind", "mode"}
        if op == "render":
            allowed.add("template")
        if op == "switch":
            allowed.add("select_mode")
        if options.keys() - allowed or op in ("count", "react") and feed[1] != "event":
            raise Refused(f"unexpected {op} options or delivery mode")
        if op == "source":
            return {}, feed
        if op == "switch":
            select = protocol("port", options.get("select_mode", "signal"))
            return {"select": select, "value": feed}, feed
        if op == "render":
            template = options.get("template", "{}")
            if not isinstance(template, str) or template.count("{}") != 1:
                raise Refused("render template needs one {} placeholder")
            return {"value": feed}, protocol("text", feed[1])
        if op == "count":
            return {"value": feed}, protocol("nat")
        if op == "hold":
            return {"value": feed}, protocol(feed[0])
        return {"value": feed}, feed
    if op == "demand" and set(options) == {"provider", "listeners", "kind", "mode"}:
        listeners = options["listeners"]
        if (not identifier(options["provider"]) or not isinstance(listeners, (list, tuple))
                or not listeners or not all(identifier(x) and x != "value" for x in listeners)
                or len(set(listeners)) != len(listeners)):
            raise Refused("demand needs a provider and distinct named interest inputs")
        data = protocol(options["kind"], options["mode"])
        return {"value": data, **{s: protocol("bool") for s in listeners}}, data
    if op == "resident" and set(options) == {"resident", "wires", "entry"}:
        return {"signal": protocol("words"), "event": protocol("words", "event")}, protocol("words")
    if op == "lookup" and set(options) == {"kind", "result_kind", "rows"}:
        return {"value": protocol(options["kind"])}, protocol(options["result_kind"])
    if op == "fold" and set(options) == {"kind", "state_kind", "initial", "rows"}:
        return {"value": protocol(options["kind"], "event")}, protocol(options["state_kind"])
    if op == "word" and set(options) == {"index"} and natural(options["index"]):
        return {"value": protocol("words")}, protocol("nat")
    if not options:
        if op == "frustum":
            return {"value": protocol("words", "event")}, protocol("words", "event")
        if op == "view":
            return {"value": protocol("text")}, protocol("text")
        if op == "not":
            return {"value": protocol("bool")}, protocol("bool")
        if op == "match":
            return {"text": protocol("text"), "query": protocol("text")}, protocol("text")
    raise Refused(f"unknown process or unexpected options: {op}")


def literal(kind, value):
    if value is None:
        raise Refused("a table entry needs a payload")
    if kind == "route" and isinstance(value, dict):
        value = Route(**value)
    return payload(kind, value)


def lookup_table(options):
    table = {}
    if not isinstance(options["rows"], (list, tuple)):
        raise Refused("lookup rows must be a sequence")
    for row in options["rows"]:
        if not isinstance(row, (list, tuple)) or len(row) != 2:
            raise Refused("lookup rows have a key and result")
        key, value = row
        key = literal(options["kind"], key)
        if key in table:
            raise Refused("ambiguous lookup key")
        table[key] = literal(options["result_kind"], value)
    return table


def fold_table(options):
    """Compile a first-order, deterministic transition table at installation."""

    state_kind, event_kind = options["state_kind"], options["kind"]
    initial = literal(state_kind, options["initial"])
    rows = options["rows"]
    if not isinstance(rows, (list, tuple)):
        raise Refused("fold rows must be a sequence")
    transitions = {}
    for row in rows:
        if not isinstance(row, (list, tuple)) or len(row) != 3:
            raise Refused("fold rows have prior state, event, and next state")
        prior, event, following = row
        key = literal(state_kind, prior), literal(event_kind, event)
        if key in transitions:
            raise Refused("ambiguous fold transition")
        transitions[key] = literal(state_kind, following)
    return initial, transitions


def payload_words(value):
    """One word per UTF-8 byte of the payload's compact JSON. The worker compares these."""
    if isinstance(value, Route):
        value = [value.provider, value.sink, value.slot, value.epoch, value.origin]
    return tuple(json_words.dumps(value).encode("utf-8"))


def words_payload(kind, words):
    value = json_words.loads(bytes(words).decode("utf-8"))
    return payload(kind, Route(*value) if kind == "route" else value)


class Names:
    """The worker addresses ports, slots and origins by number. A number is never reused."""

    def __init__(self):
        # A slot that was never bound has birth 0 in the worker and origin "local" here.
        self._numbers = {"local": 0}
        self._labels = ["local"]

    def number(self, label):
        if label not in self._numbers:
            self._numbers[label] = len(self._labels)
            self._labels.append(label)
        return self._numbers[label]

    def label(self, number):
        return self._labels[number]


@dataclass
class Slot:
    kind: str
    mode: str


@dataclass(frozen=True)
class Cell:
    """One reading of a slot's state in the worker."""
    epoch: int
    provider: str | None
    origin: str
    cursor: int | None
    value: object


@dataclass
class Port:
    op: str
    options: dict
    kind: str
    mode: str
    slots: dict[str, Slot]
    revision: int = 0
    value: object = None


@dataclass(frozen=True)
class Delivery:
    route: Route
    cursor: int
    value: object


@dataclass(frozen=True)
class Registration:
    action: str
    route: Route
    kind: str
    mode: str


class InteractionNet:
    def __init__(self, permit, *, origin="local", machine=None):
        if not identifier(origin):
            raise Refused("a receiving world needs a binding origin")
        self.origin = origin
        if not callable(permit):
            raise Refused("supply the receiving world's current route grant")
        self._permit = permit
        self._names = Names()
        self._state = LiveState()
        self._release = weakref.finalize(self, self._state.close)
        self._machine = machine
        self._residents = {}
        self._demands = {}
        self._registrations = []
        self._frusta = {}
        self._ticket_origins = {}
        self._ports = {}
        self._folds = {}
        self._lookups = {}
        self._subscribers = defaultdict(dict)
        self._queue = []
        self._patches = []
        self.turn = 0

    def close(self):
        """Stop this graph's worker. The graph cannot be used afterwards."""
        self._release()

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        self.close()

    def revoke(self, provider):
        """Withdraw the worker's grant for one provider name. Return the law's new epoch."""
        return self._edit_law(provider, False)

    def grant(self, provider):
        """Grant a provider name again. Routes still need the host's permit."""
        return self._edit_law(provider, True)

    def _edit_law(self, provider, granted):
        if not identifier(provider):
            raise Refused("a grant names a provider")
        return self._state.law(self._names.number(provider), granted)[0]

    def _granted(self, route):
        return (self._permit(route) is True
                and self._state.law_read(self._names.number(route.provider))[1])

    def node(self, name, op, **options):
        if not identifier(name) or name in self._ports:
            raise Refused("choose a fresh port name")
        inputs, output = signature(op, options)
        port = Port(op, deepcopy(options), *output, {s: Slot(*t) for s, t in inputs.items()})
        if op == "frustum":
            self._frusta[name] = frustum_view.RankedViewport()
        elif op == "demand":
            if self.protocol(options["provider"]) != (port.kind, port.mode):
                raise Refused("demand provider protocol mismatch")
            self._demands[name] = port
        elif op == "resident":
            if not callable(self._machine):
                raise Refused("installing a resident requires a machine worker")
            machine = interaction_machine.Mounted.install(name, options, self._machine)
            return self._attach_resident(name, port, machine)
        elif op == "count":
            port.value, port.revision = 0, 1
        elif op == "lookup":
            self._lookups[name] = lookup_table(port.options)
        elif op == "fold":
            port.value, self._folds[name] = fold_table(port.options)
            port.revision = 1
        self._ports[name] = port
        return name

    def frustum_state(self, name):
        """Read the committed full display on demand, including its source revision."""
        if name not in self._frusta:
            raise Refused("unknown viewport")
        view = self._frusta[name]
        return {"stream": view.stream, "revision": view.revision,
                "needs_baseline": view.needs_baseline, "screen": view.screen}

    def demand(self, name, provider, *, listeners):
        """A shared, typed boundary. Accepted Boolean interest opens its data route."""
        kind, mode = self.protocol(provider)
        return self.node(name, "demand", provider=provider, listeners=listeners,
                         kind=kind, mode=mode)

    def _wanted(self, name, update=None):
        gate = self._demands[name]
        for listener in gate.options["listeners"]:
            if update is not None and listener == update[0]:
                interested = update[1] is True  # control delivery already passed admission
            else:
                cell = self._cell(name, listener)
                route = self._route(name, listener, cell)
                interested = cell.value is True and route is not None and self._granted(route)
            if interested:
                cell = self._cell(name, "value")
                # A closed gate asks about the address its next binding would have.
                data = self._route(name, "value", cell) or Route(
                    gate.options["provider"], name, "value", cell.epoch + 1, self.origin)
                return self._granted(data)
        return False

    def _set_interest(self, name, wanted):
        port = self._demands[name]
        route = self.route(name)
        if wanted and route is None:
            route = self._rebind(port.options["provider"], name, "value")
            self._registrations.append(Registration("open", route, port.kind, port.mode))
        elif not wanted and route is not None:
            self._rebind(None, name, "value")
            self._registrations.append(Registration("close", route, port.kind, port.mode))
            if port.mode == "signal":
                self._emit(name, None)

    def take_registrations(self, provider):
        """Drain this source's ordered control messages, addressed by data binding."""
        self._port(provider)
        own, other = [], []
        for note in self._registrations:
            (own if note.route.provider == provider else other).append(note)
        self._registrations = other
        return tuple(own)

    def active_registrations(self, provider):
        """An adapter that lost its registrations can recover the current addresses."""
        self._port(provider)
        return tuple(r for r in self._subscribers.get(provider, ())
                     if r.sink in self._demands and r.slot == "value")

    def recheck_interest(self, name):
        """Use after a policy change while idle. Fork and restore also recheck leases."""
        if name not in self._demands:
            raise Refused("unknown demand boundary")
        self._set_interest(name, self._wanted(name))
        return self.route(name)

    def mount(self, name, resident, *, wires=(), entry=0):
        """Compile a guarded process and private wire stack into a live graph node."""
        return self.node(name, "resident", resident=resident, wires=wires, entry=entry)

    def _attach_resident(self, name, port, machine):
        if name in self._ports:
            raise Refused("choose a fresh port name")
        self._residents[name] = machine
        self._ticket_origins[name] = self.origin
        port.value, port.revision = machine.ticket(self.origin), 1 + len(machine.history)
        self._ports[name] = port
        return name

    def capture_resident(self, name):
        """Serialize a running resident with its private recipe and admitted replies."""
        from .interaction_package import ResidentPackage
        port = self._port(name)
        if port.op != "resident":
            raise Refused("only a live resident can be packaged")
        return ResidentPackage.capture(self._residents[name], port.options)

    def prepare_resident(self, name, package, *, allowed):
        """Audit a package without installing it. The returned commit claims a fresh name."""
        if not identifier(name) or name in self._ports or not callable(self._machine):
            raise Refused("prepare a fresh resident on a graph with a machine worker")
        options = package.options
        inputs, output = signature("resident", options)
        port = Port("resident", options, *output, {s: Slot(*t) for s, t in inputs.items()})
        machine = package.restore(name, self._machine, allowed=allowed)
        return machine, lambda: self._attach_resident(name, port, machine)

    def machine_state(self, name):
        self._port(name)
        if name not in self._residents:
            raise Refused("port is not a guarded resident")
        machine = self._residents[name]
        return {"entry": machine.entry, "pc": machine.pc,
                "offer": machine.offer, "admitted": tuple(machine.history)}

    def source(self, name, kind, *, mode="signal"):
        return self.node(name, "source", kind=kind, mode=mode)

    def _port(self, name):
        if not identifier(name) or name not in self._ports:
            raise Refused("unknown port")
        return self._ports[name]

    def _slot(self, sink, slot):
        slots = self._port(sink).slots
        if slot not in slots:
            raise Refused("no such input slot")
        return slots[slot]

    def _cell(self, sink, slot):
        kind = self._slot(sink, slot).kind
        epoch, birth, provider, cursor, words = self._state.read(
            self._names.number(sink), self._names.number(slot))
        return Cell(epoch, None if provider is None else self._names.label(provider),
                    self._names.label(birth), cursor,
                    None if words is None else words_payload(kind, words))

    @staticmethod
    def _route(sink, slot, cell):
        if cell.provider is None:
            return None
        return Route(cell.provider, sink, slot, cell.epoch, cell.origin)

    def route(self, sink, slot="value"):
        return self._route(sink, slot, self._cell(sink, slot))

    def kind(self, name):
        return self._port(name).kind

    def protocol(self, name):
        port = self._port(name)
        return port.kind, port.mode

    def value(self, name):
        return self._port(name).value

    def cursor(self, sink, slot="value"):
        return self._cell(sink, slot).cursor

    def reading(self, sink, slot="value"):
        cell = self._cell(sink, slot)
        return cell.cursor, cell.value

    def pending(self):
        return len(self._queue)

    def pending_readings(self, routes):
        """Highest still-pending cursor on each requested live binding, before grants."""
        routes = set(routes)
        pending = {}
        for event in self._queue:
            r = event.route
            if r in routes and self.route(r.sink, r.slot) == r:
                last = pending[r][0] if r in pending else self.cursor(r.sink, r.slot)
                if last is None or event.cursor > last:
                    pending[r] = (event.cursor, event.value)
        return pending

    def publish(self, name, value):
        port = self._port(name)
        if port.op != "source":
            raise Refused("only a source can publish host input")
        self._emit(name, payload(port.kind, value))

    def _emit(self, name, value):
        port = self._ports[name]
        if port.mode == "event" and value is None:
            raise Refused("an event occurrence requires a payload")
        if port.mode == "signal" and value == port.value:
            return
        port.revision += 1
        port.value = value
        if port.op == "view":
            self._patches.append({"view": name, "value": value})
        for route in self._subscribers.get(name, ()):
            self._queue.append(Delivery(route, port.revision, value))

    def _rebind(self, provider, sink, slot):
        previous = self.route(sink, slot)
        if previous is not None:
            del self._subscribers[previous.provider][previous]
        number = self._names.number
        self._state.bind(number(sink), number(slot), number(self.origin),
                         None if provider is None else number(provider))
        route = self.route(sink, slot)
        if route:
            self._subscribers[provider][route] = None
            source = self._ports[provider]
            if source.mode == "signal" and source.revision:
                self._queue.append(Delivery(route, source.revision, source.value))
        return route

    def connect(self, provider, sink, slot="value"):
        if sink in self._demands and slot == "value":
            raise Refused("demand controls its own data binding")
        binding = self._slot(sink, slot)
        if self.protocol(provider) != (binding.kind, binding.mode):
            raise Refused("route endpoints have different payload types")
        route = self._rebind(provider, sink, slot)
        self._compute(sink, slot)
        return route

    def disconnect(self, sink, slot="value"):
        if sink in self._demands and slot == "value":
            raise Refused("demand controls its own data binding")
        self._rebind(None, sink, slot)
        self._compute(sink, slot)

    def reply(self, route, cursor, value):
        if not isinstance(route, Route) or not natural(cursor):
            raise Refused("a reply needs a route and a natural source cursor")
        provider = self._port(route.provider)
        binding = self._slot(route.sink, route.slot)
        if self.protocol(route.provider) != (binding.kind, binding.mode):
            raise Refused("reply protocol disagrees with receiver")
        if provider.mode == "event" and value is None:
            raise Refused("an event occurrence requires a payload")
        self._queue.append(Delivery(route, cursor, payload(provider.kind, value)))

    def _compute(self, name, changed, *, occurrence=False):
        port = self._ports[name]

        def held(slot):
            return self._cell(name, slot)

        if port.op == "demand":
            if changed == "value":
                self._emit(name, held("value").value)
            else:
                self.recheck_interest(name)
            return
        if port.op in ("resident", "frustum"):
            # Connecting, withdrawing or changing the input alone never executes
            # the machine. Only an admitted addressed message can advance it.
            return
        if port.slots[changed].mode == "event" and not occurrence:
            # Binding a stream never fabricates an occurrence or resets its fold.
            return
        if port.op == "switch" and changed == "select":
            selected = held("select").value
            if selected not in self._ports or self.protocol(selected) != (port.kind, port.mode):
                selected = None
            if occurrence or held("value").provider != selected:
                self._rebind(selected, name, "value")
            if port.mode == "event":
                return
        if port.op == "count":
            value = port.value + 1
        elif port.op == "lookup":
            value = self._lookups[name].get(held("value").value)
        elif port.op == "fold":
            value = self._folds[name].get((port.value, held("value").value), port.value)
        elif port.op == "match":
            text, query = held("text").value, held("query").value
            value = text if None not in (text, query) and query.casefold() in text.casefold() else None
        else:
            value = held("value").value
            if value is not None:
                if port.op == "word":
                    i = port.options["index"]
                    value = value[i] if i < len(value) else None
                elif port.op == "render":
                    value = port.options.get("template", "{}").replace("{}", str(value))
                elif port.op == "not":
                    value = not value
        self._emit(name, value)

    def advance(self, *, delivered=None):
        """Apply one FIFO batch. Optionally collect its admitted reactions in order."""
        batch, self._queue = self._queue, []
        self.turn += 1
        number = self._names.number
        for i, event in enumerate(batch):
            r = event.route
            slot = self._slot(r.sink, r.slot)
            occurrence = slot.mode == "event"
            try:
                gate = self._demands.get(r.sink)
                viewport = self._frusta.get(r.sink)
                machine = self._residents.get(r.sink)
                control = gate is not None and r.slot != "value"
                if gate is not None and not control:
                    permitted = self._wanted(r.sink)
                    if not permitted:
                        self._set_interest(r.sink, False)
                else:
                    permitted = self._permit(r) is True
                envelope = (number(r.provider), number(r.sink), number(r.slot), r.epoch,
                            number(r.origin), event.cursor, permitted, occurrence,
                            None if event.value is None else payload_words(event.value))
                demand_change = patch = None
                advanced = False
                if control or viewport is not None or machine is not None:
                    # These reactions can fail. Ask first, react, then commit the same envelope.
                    decision = self._state.plan(*envelope)
                    if control and decision:
                        demand_change = self._wanted(r.sink, (r.slot, event.value))
                    if viewport is not None and decision == 2:
                        try:
                            patch = viewport.apply(event.value)
                        except Refused:
                            # The typed envelope arrived. The malformed domain packet
                            # is consumed once and cannot block the next valid frame.
                            patch = frustum_view.RejectedInput().words()
                    if machine is not None and decision == 2:
                        advanced = machine.consume(event.value, self.value(r.sink), slot.mode)
                    if self._state.mail(*envelope) != decision:
                        raise RuntimeError("the worker's commit differs from its own plan")
                else:
                    decision = self._state.mail(*envelope)
            except Exception:
                # Keep the failed event before new work. Prior deliveries stand.
                self._queue[:0] = batch[i:]
                raise
            if decision:
                if demand_change is not None:
                    self._set_interest(r.sink, demand_change)
                elif decision == 2:
                    if viewport is not None:
                        if patch is not None:
                            self._emit(r.sink, patch)
                    elif advanced:
                        self._ticket_origins[r.sink] = self.origin
                        self._emit(r.sink, machine.ticket(self.origin))
                    elif machine is None:
                        self._compute(r.sink, r.slot, occurrence=occurrence)
                    if delivered is not None:
                        delivered.append(event)
        patches, self._patches = self._patches, []
        return patches

    def snapshot(self):
        """Serialize trusted continuation state, including order of fan-out and queued work."""
        ports = {name: asdict(port) for name, port in self._ports.items()}
        for name, port in ports.items():
            for slot, record in port["slots"].items():
                record.update(asdict(self._cell(name, slot)))
        archives = {n: {"origin": self._ticket_origins[n], "history": m.history}
                    for n, m in self._residents.items()}
        return json_words.dumps(dict(version=5,
                                     frusta={n: v.snapshot() for n, v in self._frusta.items()},
                                     registrations=[asdict(n) for n in self._registrations],
                                     machines=archives, origin=self.origin, turn=self.turn, ports=ports,
                                     subscribers=[asdict(r) for provider in sorted(self._subscribers)
                                                  for r in self._subscribers[provider]],
                                     queue=[asdict(e) for e in self._queue], patches=self._patches))

    def fork(self, origin, permit, *, machine=None, machine_cut=None):
        """Choose a fresh receiver name for all future subscriptions in this fork."""
        if origin == self.origin:
            raise Refused("a fork needs its own receiving origin")
        return self.resume(self.snapshot(), permit, origin=origin,
                           machine=self._machine if machine is None else machine, machine_cut=machine_cut)

    @classmethod
    def resume(cls, image, permit, *, origin=None, machine=None, machine_cut=None):
        """Rebuild the graph against destination grants, in a fresh worker. The image contains no grant."""
        def read(kind, value):
            if kind == "route" and isinstance(value, dict):
                value = Route(**value)
            return payload(kind, value)

        net = None
        try:
            data = json_words.loads(image)
            net = cls(permit, origin=data["origin"] if origin is None else origin, machine=machine)
            number = net._names.number
            version = data["version"]
            if type(version) is not int or version not in (1, 2, 3, 4, 5) or not natural(data["turn"]):
                raise Refused("unsupported interaction image")
            net.turn = data["turn"]
            for name, saved in data["ports"].items():
                # Serializers may reorder object keys. Declare a demand gate's
                # provider chain before checking its receive protocol.
                missing = {}
                provider = name
                while provider not in net._ports:
                    if provider in missing:
                        raise Refused("cyclic demand declarations")
                    spec = data["ports"][provider]
                    missing[provider] = spec
                    if spec["op"] != "demand":
                        break
                    provider = spec["options"]["provider"]
                for node, spec in reversed(missing.items()):
                    net.node(node, spec["op"], **spec["options"])
                port = net._ports[name]
                mode = saved["mode"] if version >= 2 else "signal"
                if (saved["kind"], mode) != (port.kind, port.mode) or not natural(saved["revision"]):
                    raise Refused("invalid saved port")
                port.revision, port.value = saved["revision"], read(port.kind, saved["value"])
                if port.op in ("count", "fold") and (port.value is None or not port.revision):
                    raise Refused("saved fold is missing its state")
                if set(saved["slots"]) != set(port.slots):
                    raise Refused("saved slot signature changed")
                for slot, record in saved["slots"].items():
                    binding = port.slots[slot]
                    mode = record["mode"] if version >= 2 else "signal"
                    if ((record["kind"], mode) != (binding.kind, binding.mode) or not natural(record["epoch"])
                            or record["cursor"] is not None and not natural(record["cursor"])):
                        raise Refused("invalid saved binding")
                    provider = record["provider"]
                    if not identifier(record["origin"]) or provider is not None and not identifier(provider):
                        raise Refused("invalid binding origin or provider")
                    value = read(binding.kind, record["value"])
                    if not net._state.restore(
                            number(name), number(slot), record["epoch"], number(record["origin"]),
                            None if provider is None else number(provider), record["cursor"],
                            None if value is None else payload_words(value)):
                        raise RuntimeError("a fresh worker refused a saved binding")
            frusta = data["frusta"] if version >= 5 else {}
            if set(frusta) != set(net._frusta):
                raise Refused("missing or unexpected viewport residual")
            for name, residual in frusta.items():
                net._frusta[name] = frustum_view.RankedViewport.restore(residual)
                if net._ports[name].value is not None:
                    frustum_view.decode_patch(net._ports[name].value)
            archives = data["machines"] if version >= 3 else {}
            if set(archives) != set(net._residents):
                raise Refused("incomplete machine archive")
            if machine_cut is not None and not isinstance(machine_cut, dict):
                raise Refused("a receiving machine cut maps names to approved control/message pairs")
            for name, archive in archives.items():
                mounted = net._residents[name]
                ticket_origin = archive["origin"]
                if not identifier(ticket_origin):
                    raise Refused("invalid archived offer origin")
                mounted.replay(archive["history"], None if machine_cut is None else machine_cut.get(name, ()))
                net._ticket_origins[name] = ticket_origin
                port = net._ports[name]
                if port.value != mounted.ticket(ticket_origin) or port.revision != 1 + len(mounted.history):
                    raise Refused("saved offer disagrees with admitted machine history")
            expected = {net.route(n, s) for n, p in net._ports.items() for s in p.slots} - {None}
            for row in data["subscribers"]:
                r = Route(**row)
                binding = net._slot(r.sink, r.slot)
                if r not in expected or net.protocol(r.provider) != (binding.kind, binding.mode):
                    raise Refused("invalid saved subscription")
                net._subscribers[r.provider][r] = None
                expected.remove(r)
            if expected:
                raise Refused("incomplete saved subscriptions")
            for name, gate in net._demands.items():
                provider = gate.options["provider"]
                binding = net.route(name)
                if (net.protocol(provider) != (gate.kind, gate.mode)
                        or binding is not None and binding.provider != provider):
                    raise Refused("invalid demand provider or saved data binding")
            for row in data["queue"]:
                r = Route(**row["route"])
                net.reply(r, row["cursor"], read(net._port(r.provider).kind, row["value"]))
            for patch in data["patches"]:
                if net._port(patch["view"]).op != "view":
                    raise Refused("invalid pending view patch")
                net._patches.append({"view": patch["view"], "value": read("text", patch["value"])})
            moved = net.origin != data["origin"]
            if version >= 4 and not moved:
                for row in data["registrations"]:
                    r = Route(**row["route"])
                    gate = net._demands.get(r.sink)
                    if (gate is None or r.slot != "value" or gate.options["provider"] != r.provider
                            or row["action"] not in ("open", "close")
                            or net.protocol(r.provider) != (row["kind"], row["mode"])):
                        raise Refused("invalid archived interest registration")
                    net._registrations.append(Registration(row["action"], r, gate.kind, gate.mode))
            if moved:
                # A fork cannot cancel the parent's external subscription. Drop
                # inherited control notifications and negotiate its own data route.
                for name, gate in net._demands.items():
                    if net.route(name) is not None:
                        net._rebind(None, name, "value")
                        if gate.mode == "signal":
                            net._emit(name, None)
            for name in net._demands:
                net.recheck_interest(name)
        except BaseException as error:
            if net is not None:
                net.close()
            if isinstance(error, (KeyError, AttributeError, TypeError)):
                raise Refused("malformed interaction image") from error
            raise
        return net
