"""Replace a live finite resident through an addressed event in an InteractionNet.

The public socket is an ordinary signal hold. An installation creates a new
private resident, connects its signal and event inputs, and rebinds the hold.
The native machine checks the source, wire stack and receiving replay cut.
Registry grants are local synchronous decisions; snapshots contain data only.
"""
from collections import deque
from dataclasses import asdict, dataclass, field
from uuid import uuid4

from . import json_words
from .interaction_contract import ContractFailure, ContractWitness, InteractionContract
from .interaction_machine import ReplayRefused, _nat, _offer
from .interaction_net import Delivery, InteractionNet, Route, identifier
from .interaction_package import (
    EnvelopedPackage, ReplayStages, ResidentPackage, _Reader, decode_package, replay_rows,
)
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
    world: int | None = None

    def address(self, package, *, witness=None):
        header = (*_string(self.origin), self.incarnation, *_string(self.socket),
                  self.generation, len(self.ticket), *self.ticket)
        body = package.words()
        if witness is not None:
            if self.world is None or not isinstance(witness, ContractWitness):
                raise Refused("a carried relation needs an indexed socket and a contract witness")
            rel = witness.relation
            return (3, *header, self.world, len(body), *body, len(rel), *(n for p in rel for n in p))
        return (1, *header, *body) if self.world is None else (2, *header, self.world, *body)

    @classmethod
    def unpack(cls, packet):
        """Recover the target, resident package and optional proposed relation."""
        reader = _Reader(packet)
        version = reader.word()
        if version not in (1, 2, 3):
            raise Refused("unknown installation protocol")
        target = cls(_name(reader), reader.word(), _name(reader), reader.word(),
                     reader.take(reader.word()), reader.word() if version >= 2 else None)
        if version == 3:
            package = decode_package(reader.take(reader.word()))
            relation = reader.many(lambda: reader.take(2))
            reader.finish()
            return target, package, relation
        return target, decode_package(reader.take(len(reader.words) - reader.pos)), None

    @classmethod
    def decode(cls, packet):
        return cls.unpack(packet)[:2]


@dataclass(frozen=True)
class Request:
    target: Target
    route: Route
    cursor: int
    package: ResidentPackage | EnvelopedPackage
    relation: tuple | None = None


@dataclass(frozen=True)
class Lease:
    request: Request
    allowed: tuple | ReplayStages
    extra_pairs: tuple = ()

    @classmethod
    def issue(cls, request, allowed, *, extra_pairs=()):
        """Supply receiving replay grants and any new control/world witness pairs."""
        rows = allowed if isinstance(allowed, ReplayStages) else replay_rows(allowed)
        return cls(request, rows, tuple((_nat(pc), _nat(world)) for pc, world in extra_pairs))


@dataclass(frozen=True)
class Outcome:
    status: str
    socket: str
    delivery: Delivery
    detail: str = ""
    missing: tuple = ()
    conflicts: tuple = ()


@dataclass
class _Socket:
    active: str
    signature: frozenset | None
    inbox: str
    generation: int = 0
    deferred: list = field(default_factory=list)
    receipts: list = field(default_factory=list)
    contract: InteractionContract | None = None
    start_world: int | None = None
    start_after: int = 0
    seen: int = 0
    at_world: int | None = None
    witness: ContractWitness | None = None

    def checkpoint(self, world, offset):
        self.start_world = self.at_world = world
        self.start_after = self.seen = offset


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
        self._boundaries = {}
        self._ready = deque()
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
        if resident in self._boundaries:
            return self._boundaries[resident].capture(self.net._residents[resident])
        return self.net.capture_resident(resident)

    def open(self, name, original_port, *, ingress, signal=None, event=None, signature=None,
             contract=None, world=0):
        """Publish one stable socket, with an event channel carrying future packages."""
        original = self.capture(original_port)
        if contract is not None and not isinstance(contract, InteractionContract):
            raise Refused("expected a finite public interaction contract")
        menu = None if signature is None and contract is not None else frozenset(
            original.signature if signature is None else
            (_offer(tuple(map(_nat, offer))) for offer in signature))
        if menu is not None and not menu.issuperset(original.signature):
            raise Refused("the initial resident exceeds its socket contract")
        witness = None if contract is None else contract.refinement(self.net._residents[original_port], world)
        if isinstance(witness, ContractFailure):
            raise Refused("the resident has a future outside the opening public world")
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
        s = self._slots[name] = _Socket(original_port, menu, inbox, contract=contract, witness=witness)
        s.checkpoint(world if contract is not None else None, len(original.history))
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
        if s.contract is not None:
            tape = self.net._residents[s.active].history
            if s.seen > len(tape):
                raise Refused("the resident lost its admitted public prefix")
            while s.seen < len(tape):
                s.at_world = s.contract.advance(s.at_world, tape[s.seen])
                s.seen += 1
        return Target(self.net.origin, self._incarnation, name, s.generation,
                      self.net.value(s.active), s.at_world)

    def request(self, name, package, *, witness=None):
        return self.cut(name).address(package, witness=witness)

    def certificate(self, name):
        """Recheck the installed finite relation at the current root, without searching again."""
        socket = self._slot(name)
        if socket.witness is None:
            raise Refused("this socket has no indexed contract")
        machine = self.net._residents[socket.active]
        world = self.cut(name).world
        witness = ContractWitness(socket.contract, (machine.pc, world), socket.witness.relation)
        if not witness.check(machine, world):
            raise Refused("the current public cut is outside its installed relation")
        return witness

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
            target, package, relation = Target.unpack(envelope.value)
        except Refused as error:
            return result("invalid", str(error))
        request = Request(target, envelope.route, envelope.cursor, package, relation)
        if not self._bound(name, request):
            return result("stale")
        if self.net._permit(request.route) is not True:
            return result("denied")
        lease = self.authority(request)
        if lease is None:
            return result("deferred")
        if not isinstance(lease, Lease) or lease.request != request:
            return result("denied")
        if isinstance(package, EnvelopedPackage) != isinstance(lease.allowed, ReplayStages):
            return result("denied", "the replay grant must match the package's wire stages")
        if socket.contract is None and (relation is not None or lease.extra_pairs):
            return result("incompatible", "a carried relation needs an indexed socket")
        if socket.signature is not None and not socket.signature.issuperset(package.signature):
            return result("incompatible")
        next_name = self._private(name, f"{socket.generation + 1}/{self._incarnation}")
        if next_name in self.net._ports:
            return result("invalid", "the private generation name is already occupied")
        try:
            candidate, install = self.net.prepare_resident(next_name, package, allowed=lease.allowed)
            witness = None
            if relation is not None or lease.extra_pairs:
                proposed = tuple(dict.fromkeys((*(() if relation is None else relation), *lease.extra_pairs)))
                witness = ContractWitness(socket.contract, (candidate.pc, target.world), proposed)
                if not witness.check(candidate, target.world):
                    missing, conflicts = witness.gaps(candidate, target.world)
                    status = "invalid-witness" if conflicts else "needs-evidence"
                    return Outcome(status, name, envelope, "the proposed relation is open or inconsistent",
                                   missing, conflicts)
            elif socket.contract is not None:
                witness = socket.contract.refinement(candidate, target.world)
            if isinstance(witness, ContractFailure):
                return result("incompatible", f"world {witness.world}, control {witness.pc},"
                              f" after reply tags {tuple(tag for _, tag in witness.trace)}")
        except ReplayRefused as error:
            return result("replay-refused", str(error))
        except Refused as error:
            return result("invalid", str(error))
        if not self._bound(name, request):
            return result("stale")
        if self.net._permit(request.route) is not True:
            return result("denied")
        install()
        if isinstance(package, EnvelopedPackage):
            self._boundaries[next_name] = package
        for mode in ("event", "signal"):
            route = self.net.route(socket.active, mode)
            if route is not None:
                self.net.disconnect(socket.active, mode)
                self.net.connect(route.provider, next_name, mode)
        self.net.connect(next_name, name)
        socket.active = next_name
        socket.generation += 1
        socket.checkpoint(target.world, len(candidate.history))
        socket.witness = witness
        socket.receipts.append(envelope)
        return result("installed")

    def _drain(self):
        done = []
        while self._ready:
            envelope = self._ready[0]
            outcome = self._apply(envelope)
            if outcome.status in ("deferred", "needs-evidence"):
                self._slot(outcome.socket).deferred.append(envelope)
            self._ready.popleft()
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
        rows = {name: dict(active=s.active, signature=None if s.signature is None else sorted(s.signature),
                           inbox=s.inbox, contract=None if s.contract is None else s.contract.words(),
                           relation=None if s.witness is None else s.witness.relation,
                           start_world=s.start_world, start_after=s.start_after,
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
        receiving = {} if machine_cut is None else machine_cut
        if not isinstance(receiving, dict):
            raise Refused("a receiving cut maps resident names to replay grants")
        active_cut = {n: cut.outer if isinstance(cut, ReplayStages) else cut
                      for n, cut in receiving.items()}
        net = InteractionNet.resume(data["graph"], permit, origin=origin, machine_cut=active_cut, **workers)
        registry = cls(net, authority)
        if net.origin == home:
            registry._incarnation = _nat(data["incarnation"])
        for name, row in data["slots"].items():
            active, inbox = row["active"], row["inbox"]
            menu = None if row["signature"] is None else frozenset(
                _offer(tuple(map(_nat, o))) for o in row["signature"])
            contract = row.get("contract")
            if contract is not None:
                contract = InteractionContract.from_words(contract)
            if (net._port(active).op != "resident" or net._port(name).op != "hold"
                    or net._port(inbox).op != "react" or inbox != registry._private(name, "inbox")
                    or net.protocol(inbox) != ("words", "event") or net.route(name) is None
                    or net.route(name).provider != active or inbox in registry._addresses
                    or menu is None and contract is None
                    or menu is not None and not menu.issuperset(registry.capture(active).signature)):
                raise Refused("invalid installation socket topology or contract")
            deferred = list(map(_delivery, row["deferred"]))
            receipts = list(map(_delivery, row["receipts"]))
            if (any(e.route.sink != inbox or e.route.slot != "value" for e in deferred + receipts)
                    or len(receipts) != _nat(row["generation"])):
                raise Refused("invalid installation receipt journal")
            for generation, envelope in enumerate(receipts):
                target, package = Target.decode(envelope.value)
                if target.socket != name or target.generation != generation:
                    raise Refused("the installed package is recorded at another socket generation")
                resident = registry._private(name, f"{generation + 1}/{target.incarnation}")
                mounted = net._residents.get(resident)
                if mounted is None or tuple(mounted.history[:len(package.history)]) != package.history:
                    raise Refused("the installed package is missing from this resident's history")
                staged = isinstance(package, EnvelopedPackage)
                cut = receiving.get(resident, ReplayStages((), ()) if staged else ())
                admitted = package.restore(resident, net._machine, allowed=cut)
                if (admitted.entry, admitted.code) != (mounted.entry, mounted.code):
                    raise Refused("installation receipt no longer matches the live resident")
                if staged:
                    registry._boundaries[resident] = package
            s = registry._slots[name] = _Socket(active, menu, inbox, len(receipts), deferred, receipts,
                                                contract)
            s.checkpoint(row.get("start_world"), _nat(row.get("start_after", 0)))
            if contract is not None:
                machine = net._residents[active]
                world = registry.cut(name).world
                relation = row.get("relation")
                if relation is None:
                    witness = contract.refinement(machine, world)
                    if isinstance(witness, ContractFailure):
                        raise Refused("the reopened resident exceeds its receiving public world")
                else:
                    witness = ContractWitness(contract, (machine.pc, world), tuple(map(tuple, relation)))
                    if not witness.check(machine, world):
                        raise Refused("the saved relation fails at the reopened public cut")
                s.witness = witness
            registry._addresses[inbox] = name
        registry._ready = deque(map(_delivery, data["ready"]))
        if any(isinstance(cut, ReplayStages) and n not in registry._boundaries
               for n, cut in receiving.items()):
            raise Refused("staged receiving grants require a matching installed wire boundary")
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
