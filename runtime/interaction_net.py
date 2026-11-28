"""A portable, turn-based graph of typed state signals and incremental view patches.

Each input slot has one subscription. Delivery uses its incarnation and source
cursor, and asks the receiver's current grant function. Each advance consumes
one finite FIFO batch. Local outputs invalidate only their direct subscribers;
even feedback crosses the next-turn barrier. Snapshots are trusted local state
captures, not authority tokens or independently certified computation proofs.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import asdict, dataclass

from . import json_words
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
    if op in ("source", "hold", "switch", "render"):
        kind = options.get("kind", "text")
        if kind not in KINDS:
            raise Refused("unknown port kind")
        allowed = {"kind", "template"} if op == "render" else {"kind"}
        if options.keys() - allowed:
            raise Refused(f"unexpected {op} options")
        if op == "source":
            return {}, kind
        if op == "switch":
            return {"select": "port", "value": kind}, kind
        if op == "render":
            template = options.get("template", "{}")
            if not isinstance(template, str) or template.count("{}") != 1:
                raise Refused("render template needs one {} placeholder")
            return {"value": kind}, "text"
        return {"value": kind}, kind
    if op == "word" and set(options) == {"index"} and natural(options["index"]):
        return {"value": "words"}, "nat"
    if not options:
        if op == "view":
            return {"value": "text"}, "text"
        if op == "not":
            return {"value": "bool"}, "bool"
        if op == "match":
            return {"text": "text", "query": "text"}, "text"
    raise Refused(f"unknown process or unexpected options: {op}")


@dataclass
class Slot:
    kind: str
    epoch: int = 0
    provider: str | None = None
    origin: str = "local"
    cursor: int | None = None
    value: object = None


@dataclass
class Port:
    op: str
    options: dict
    kind: str
    slots: dict[str, Slot]
    revision: int = 0
    value: object = None


@dataclass(frozen=True)
class Delivery:
    route: Route
    cursor: int
    value: object


class InteractionNet:
    def __init__(self, permit, *, origin="local"):
        if not identifier(origin):
            raise Refused("a receiving world needs a binding origin")
        self.origin = origin
        if not callable(permit):
            raise Refused("supply the receiving world's current route grant")
        self._permit = permit
        self._ports = {}
        self._subscribers = defaultdict(dict)
        self._queue = []
        self._patches = []
        self.turn = 0

    def node(self, name, op, **options):
        if not identifier(name) or name in self._ports:
            raise Refused("choose a fresh port name")
        inputs, kind = signature(op, options)
        self._ports[name] = Port(op, dict(options), kind,
                                 {slot: Slot(t) for slot, t in inputs.items()})
        return name

    def source(self, name, kind):
        return self.node(name, "source", kind=kind)

    def _port(self, name):
        if not identifier(name) or name not in self._ports:
            raise Refused("unknown port")
        return self._ports[name]

    def _slot(self, sink, slot):
        slots = self._port(sink).slots
        if slot not in slots:
            raise Refused("no such input slot")
        return slots[slot]

    def route(self, sink, slot="value"):
        binding = self._slot(sink, slot)
        if binding.provider is None:
            return None
        return Route(binding.provider, sink, slot, binding.epoch, binding.origin)

    def kind(self, name):
        return self._port(name).kind

    def value(self, name):
        return self._port(name).value

    def cursor(self, sink, slot="value"):
        return self._slot(sink, slot).cursor

    def reading(self, sink, slot="value"):
        binding = self._slot(sink, slot)
        return binding.cursor, binding.value

    def pending(self):
        return len(self._queue)

    def publish(self, name, value):
        port = self._port(name)
        if port.op != "source":
            raise Refused("only a source can publish host input")
        self._emit(name, payload(port.kind, value))

    def _emit(self, name, value):
        port = self._ports[name]
        if value == port.value:
            return
        port.revision += 1
        port.value = value
        if port.op == "view":
            self._patches.append({"view": name, "value": value})
        for route in self._subscribers.get(name, ()):
            self._queue.append(Delivery(route, port.revision, value))

    def _rebind(self, provider, sink, slot):
        binding = self._slot(sink, slot)
        previous = self.route(sink, slot)
        if previous is not None:
            del self._subscribers[previous.provider][previous]
        binding.epoch += 1
        binding.origin = self.origin
        binding.provider = provider
        binding.cursor = None
        binding.value = None
        route = self.route(sink, slot)
        if route:
            self._subscribers[provider][route] = None
            source = self._ports[provider]
            if source.revision:
                self._queue.append(Delivery(route, source.revision, source.value))
        return route

    def connect(self, provider, sink, slot="value"):
        binding = self._slot(sink, slot)
        if self._port(provider).kind != binding.kind:
            raise Refused("route endpoints have different payload types")
        route = self._rebind(provider, sink, slot)
        self._compute(sink, slot)
        return route

    def disconnect(self, sink, slot="value"):
        self._rebind(None, sink, slot)
        self._compute(sink, slot)

    def reply(self, route, cursor, value):
        if not isinstance(route, Route) or not natural(cursor):
            raise Refused("a reply needs a route and a natural source cursor")
        provider = self._port(route.provider)
        if self._slot(route.sink, route.slot).kind != provider.kind:
            raise Refused("reply payload type disagrees with receiver")
        self._queue.append(Delivery(route, cursor, payload(provider.kind, value)))

    def _compute(self, name, changed):
        port = self._ports[name]
        data = port.slots
        if port.op == "switch" and changed == "select":
            selected = data["select"].value
            if selected not in self._ports or self._ports[selected].kind != port.kind:
                selected = None
            if data["value"].provider != selected:
                self._rebind(selected, name, "value")
        if port.op == "match":
            text, query = data["text"].value, data["query"].value
            value = text if None not in (text, query) and query.casefold() in text.casefold() else None
        else:
            value = data["value"].value
            if value is not None:
                if port.op == "word":
                    i = port.options["index"]
                    value = value[i] if i < len(value) else None
                elif port.op == "render":
                    value = port.options.get("template", "{}").replace("{}", str(value))
                elif port.op == "not":
                    value = not value
        self._emit(name, value)

    def advance(self):
        """Apply one FIFO batch, emitting patches and leaving new messages pending."""
        batch, self._queue = self._queue, []
        self.turn += 1
        for i, event in enumerate(batch):
            r = event.route
            slot = self._slot(r.sink, r.slot)
            if self.route(r.sink, r.slot) != r:
                continue
            try:
                allowed = self._permit(r)
            except Exception:
                # Previously delivered events and their patches remain committed.
                # Resume from the failed grant check ahead of newly generated work.
                self._queue[:0] = batch[i:]
                raise
            if allowed is not True:
                continue
            if slot.cursor is not None and event.cursor <= slot.cursor:
                continue
            slot.cursor = event.cursor
            if slot.value != event.value:
                slot.value = event.value
                self._compute(r.sink, r.slot)
        patches, self._patches = self._patches, []
        return patches

    def snapshot(self):
        """Serialize trusted continuation state, including order of fan-out and queued work."""
        ports = {name: asdict(port) for name, port in self._ports.items()}
        return json_words.dumps(dict(version=1, origin=self.origin, turn=self.turn, ports=ports,
                                     subscribers=[asdict(r) for provider in sorted(self._subscribers)
                                                  for r in self._subscribers[provider]],
                                     queue=[asdict(e) for e in self._queue], patches=self._patches))

    def fork(self, origin, permit):
        """Choose a fresh receiver name for all future subscriptions in this fork."""
        if origin == self.origin:
            raise Refused("a fork needs its own receiving origin")
        return self.resume(self.snapshot(), permit, origin=origin)

    @classmethod
    def resume(cls, image, permit, *, origin=None):
        """Rebuild the graph against destination grants. The image contains no grant."""
        def read(kind, value):
            if kind == "route" and isinstance(value, dict):
                value = Route(**value)
            return payload(kind, value)

        try:
            data = json_words.loads(image)
            net = cls(permit, origin=data["origin"] if origin is None else origin)
            if type(data["version"]) is not int or data["version"] != 1 or not natural(data["turn"]):
                raise Refused("unsupported interaction image")
            net.turn = data["turn"]
            for name, saved in data["ports"].items():
                net.node(name, saved["op"], **saved["options"])
                port = net._ports[name]
                if saved["kind"] != port.kind or not natural(saved["revision"]):
                    raise Refused("invalid saved port")
                port.revision, port.value = saved["revision"], read(port.kind, saved["value"])
                if set(saved["slots"]) != set(port.slots):
                    raise Refused("saved slot signature changed")
                for slot, record in saved["slots"].items():
                    binding = port.slots[slot]
                    if (record["kind"] != binding.kind or not natural(record["epoch"])
                            or record["cursor"] is not None and not natural(record["cursor"])):
                        raise Refused("invalid saved binding")
                    binding.epoch, binding.provider = record["epoch"], record["provider"]
                    if not identifier(record["origin"]):
                        raise Refused("invalid binding origin")
                    binding.origin = record["origin"]
                    binding.cursor, binding.value = record["cursor"], read(binding.kind, record["value"])
            expected = {net.route(n, s) for n, p in net._ports.items() for s in p.slots} - {None}
            for row in data["subscribers"]:
                r = Route(**row)
                if r not in expected or net._port(r.provider).kind != net._slot(r.sink, r.slot).kind:
                    raise Refused("invalid saved subscription")
                net._subscribers[r.provider][r] = None
                expected.remove(r)
            if expected:
                raise Refused("incomplete saved subscriptions")
            for row in data["queue"]:
                r = Route(**row["route"])
                net.reply(r, row["cursor"], read(net._port(r.provider).kind, row["value"]))
            for patch in data["patches"]:
                if net._port(patch["view"]).op != "view":
                    raise Refused("invalid pending view patch")
                net._patches.append({"view": patch["view"], "value": read("text", patch["value"])})
        except (KeyError, AttributeError, TypeError) as error:
            raise Refused("malformed interaction image") from error
        return net
