"""Replace a live finite resident through an addressed event in an InteractionNet.

The public socket is an ordinary signal hold. An installation creates a new
private resident, connects its signal and event inputs, and rebinds the hold.
The native machine checks the source, wire stack and receiving replay cut.
Registry grants are local synchronous decisions; snapshots contain data only.
"""
from dataclasses import asdict, dataclass, field
from uuid import uuid4

from . import json_words
from .interaction_machine import ReplayRefused, _nat, _offer
from .interaction_net import Delivery, InteractionNet, Route, identifier
from .interaction_package import ResidentPackage, _Reader
from .vat import Refused


def _name(words):
    try:
        name = "".join(chr(x) for x in words.take(words.word()))
    except (ValueError, OverflowError) as error:
        raise Refused("invalid installation address") from error
    if not identifier(name):
        raise Refused("empty installation address")
    return name


def _string(s):
    return len(s), *map(ord, s)


@dataclass(frozen=True)
class Target:
    origin: str
    incarnation: int
    socket: str
    generation: int
    ticket: tuple

    def address(self, package):
        return (1, *_string(self.origin), self.incarnation, *_string(self.socket),
                self.generation, len(self.ticket), *self.ticket, *package.words())

    @classmethod
    def decode(cls, packet):
        reader = _Reader(packet)
        if reader.word() != 1:
            raise Refused("unknown installation protocol")
        target = cls(_name(reader), reader.word(), _name(reader), reader.word(),
                     reader.take(reader.word()))
        return target, ResidentPackage.from_words(reader.take(len(reader.words) - reader.pos))


@dataclass(frozen=True)
class Request:
    target: Target
    route: Route
    cursor: int
    package: ResidentPackage


@dataclass(frozen=True)
class Lease:
    request: Request
    allowed: tuple

    @classmethod
    def issue(cls, request, allowed):
        """Supply independently authorized issuing controls and full replay messages."""
        return cls(request, tuple((_nat(pc), tuple(map(_nat, msg))) for pc, msg in allowed))


@dataclass(frozen=True)
class Outcome:
    status: str
    socket: str
    delivery: Delivery
    detail: str = ""


@dataclass
class _Socket:
    active: str
    signature: frozenset
    inbox: str
    generation: int = 0
    deferred: list = field(default_factory=list)
    receipts: list = field(default_factory=list)


def _delivery(data):
    return Delivery(Route(**data["route"]), _nat(data["cursor"]), tuple(map(_nat, data["value"])))


class Registry:
    def __init__(self, net, authority):
        if not callable(authority):
            raise Refused("the receiving vat must supply an installation authority")
        self.net, self.authority = net, authority
        self._incarnation = uuid4().int
        self._slots = {}
        self._addresses = {}
        self._ready = []
        self.outcomes = ()

    @staticmethod
    def _private(socket, suffix):
        return f"install/{len(socket)}:{socket}/{suffix}"

    def _slot(self, name):
        if name not in self._slots:
            raise Refused("unknown installation socket")
        return self._slots[name]

    def capture(self, resident):
        """Capture the recipe and the exact running private control of a mounted port."""
        return self.net.capture_resident(resident)

    def open(self, name, original_port, *, ingress, signal=None, event=None, signature=None):
        """Publish one stable socket, with an event channel carrying future packages."""
        original = self.capture(original_port)
        contract = frozenset(original.signature if signature is None else
                             (_offer(tuple(map(_nat, offer))) for offer in signature))
        if not contract.issuperset(original.signature):
            raise Refused("the initial resident exceeds its socket contract")
        if not identifier(name):
            raise Refused("the public socket needs a name")
        inbox = self._private(name, "inbox")
        if name in self.net._ports or inbox in self.net._ports:
            raise Refused("installation socket name is already in use")
        if any(s.active == original_port for s in self._slots.values()):
            raise Refused("the resident is already owned by an installation socket")
        if self.net.protocol(ingress) != ("words", "event"):
            raise Refused("the installation channel must deliver word events")
        for provider, mode in ((signal, "signal"), (event, "event")):
            if provider is not None and self.net.protocol(provider) != ("words", mode):
                raise Refused("public replies need the appropriate word channel")
        self.net.node(inbox, "react", kind="words")
        self.net.node(name, "hold", kind="words")
        self.net.connect(ingress, inbox)
        for provider, mode in ((signal, "signal"), (event, "event")):
            if provider is not None:
                self.net.connect(provider, original_port, mode)
        self.net.connect(original_port, name)
        self._slots[name] = _Socket(original_port, contract, inbox)
        self._addresses[inbox] = name
        return name

    def active(self, name):
        return self._slot(name).active

    def pending(self, name):
        return tuple(self._slot(name).deferred)

    def receipts(self, name):
        """The exact committed delivery envelopes in generation order."""
        return tuple(self._slot(name).receipts)

    def cut(self, name):
        s = self._slot(name)
        return Target(self.net.origin, self._incarnation, name, s.generation,
                      self.net.value(s.active))

    def request(self, name, package):
        return self.cut(name).address(package)

    def _bound(self, name, request):
        return (request.target == self.cut(name)
                and self.net.route(self._slot(name).inbox) == request.route
                and self.net.route(name) is not None
                and self.net.route(name).provider == self.active(name))

    def _apply(self, envelope):
        name = self._addresses[envelope.route.sink]
        socket = self._slot(name)

        def result(status, detail=""):
            return Outcome(status, name, envelope, detail)

        try:
            target, package = Target.decode(envelope.value)
        except Refused as error:
            return result("invalid", str(error))
        request = Request(target, envelope.route, envelope.cursor, package)
        if not self._bound(name, request):
            return result("stale")
        if self.net._permit(request.route) is not True:
            return result("denied")
        lease = self.authority(request)
        if lease is None:
            return result("deferred")
        if not isinstance(lease, Lease) or lease.request != request:
            return result("denied")
        if not socket.signature.issuperset(package.signature):
            return result("incompatible")
        next_name = self._private(name, f"{socket.generation + 1}/{self._incarnation}")
        if next_name in self.net._ports:
            return result("invalid", "the private generation name is already occupied")
        try:
            candidate, install = self.net.prepare_resident(next_name, package, allowed=lease.allowed)
        except ReplayRefused as error:
            return result("replay-refused", str(error))
        except Refused as error:
            return result("invalid", str(error))
        if not self._bound(name, request):
            return result("stale")
        if self.net._permit(request.route) is not True:
            return result("denied")
        install()
        for mode in ("event", "signal"):
            route = self.net.route(socket.active, mode)
            if route is not None:
                self.net.disconnect(socket.active, mode)
                self.net.connect(route.provider, next_name, mode)
        self.net.connect(next_name, name)
        socket.active = next_name
        socket.generation += 1
        socket.receipts.append(envelope)
        return result("installed")

    def _drain(self):
        done = []
        while self._ready:
            envelope = self._ready[0]
            outcome = self._apply(envelope)
            if outcome.status == "deferred":
                self._slot(outcome.socket).deferred.append(envelope)
            self._ready.pop(0)
            done.append(outcome)
        self.outcomes = tuple(done)

    def advance(self):
        """Apply a FIFO turn then decide all its installation events, in delivery order."""
        delivered = []
        try:
            patches = self.net.advance(delivered=delivered)
        finally:
            self._ready.extend(e for e in delivered if e.route.sink in self._addresses)
        self._drain()
        return patches

    def retry(self, name):
        """Reconsider deferred deliveries at the current cut, in their receipt order."""
        socket = self._slot(name)
        self._ready.extend(socket.deferred)
        socket.deferred.clear()
        self._drain()
        return self.outcomes

    def snapshot(self):
        rows = {name: dict(active=s.active, signature=sorted(s.signature), inbox=s.inbox,
                           generation=s.generation, deferred=list(map(asdict, s.deferred)),
                           receipts=list(map(asdict, s.receipts)))
                for name, s in self._slots.items()}
        return json_words.dumps(dict(version=1, graph=self.net.snapshot(), slots=rows,
                                     incarnation=self._incarnation, ready=list(map(asdict, self._ready))))

    @classmethod
    def resume(cls, image, permit, authority, *, origin=None, machine_cut=None, **workers):
        """Rebuild a trusted snapshot. A new origin receives its own installation identity."""
        data = json_words.loads(image)
        if data["version"] != 1:
            raise Refused("unknown installation image")
        home = json_words.loads(data["graph"])["origin"]
        net = InteractionNet.resume(data["graph"], permit, origin=origin,
                                    machine_cut={} if machine_cut is None else machine_cut, **workers)
        registry = cls(net, authority)
        if net.origin == home:
            registry._incarnation = _nat(data["incarnation"])
        for name, row in data["slots"].items():
            active, inbox = row["active"], row["inbox"]
            menu = frozenset(_offer(tuple(map(_nat, o))) for o in row["signature"])
            if (net._port(active).op != "resident" or net._port(name).op != "hold"
                    or net._port(inbox).op != "react" or inbox != registry._private(name, "inbox")
                    or net.protocol(inbox) != ("words", "event") or net.route(name) is None
                    or net.route(name).provider != active or inbox in registry._addresses
                    or not menu.issuperset(registry.capture(active).signature)):
                raise Refused("invalid installation socket topology or contract")
            deferred = list(map(_delivery, row["deferred"]))
            receipts = list(map(_delivery, row["receipts"]))
            if (any(e.route.sink != inbox or e.route.slot != "value" for e in deferred + receipts)
                    or len(receipts) != _nat(row["generation"])):
                raise Refused("invalid installation receipt journal")
            registry._slots[name] = _Socket(active, menu, inbox, len(receipts), deferred, receipts)
            registry._addresses[inbox] = name
        registry._ready = list(map(_delivery, data["ready"]))
        if any(e.route.sink not in registry._addresses for e in registry._ready):
            raise Refused("unaddressed saved installation")
        return registry

    def fork(self, origin, permit, authority, *, machine_cut=None, **workers):
        if origin == self.net.origin:
            raise Refused("fork the receiving vat at a fresh origin")
        workers.setdefault("machine", self.net._machine)
        workers.setdefault("admission", self.net._admission)
        return self.resume(self.snapshot(), permit, authority, origin=origin,
                           machine_cut=machine_cut, **workers)
