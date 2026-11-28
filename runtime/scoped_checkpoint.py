"""Capture an interrupted lexical call by its reproducible source and receipts.

One image owns its isolated collection of logical vats. Replay interprets their
code and reruns the native expression/answer checks against a fresh local net.
Only the store publishes a step. Policy arguments always belong to that store.
"""
from dataclasses import asdict

from . import json_words, scoped_policy
from .scoped_family_session import FamilyWait
from .operation_program import OperationProgram
from .scoped_operations import Binding, CallReceipt, Completion, Invocation, Operation, OperationFabric
from .vat import Refused


def _copy(value):
    return json_words.loads(json_words.dumps(value))


def _same(a, b):
    # Python considers True and 1 equal. Bool and Nat are different field types.
    return json_words.dumps(a, sort_keys=True) == json_words.dumps(b, sort_keys=True)


def _fields(value, names):
    if not isinstance(value, dict) or set(value) != set(names.split()):
        raise Refused(f"expected scoped checkpoint fields {names}")


def validate_policy(policy):
    """Check the local decision language when installing a branch or editing its cut."""
    scoped_policy.Policy(policy)


class _ReplayFabric(OperationFabric):
    def __init__(self, kernel, policy):
        self.grants = []
        self.transits = []
        self.reads = []
        self.replaying = None
        self.set_policy(policy)
        super().__init__(kernel, authorize=self._allowed, family_facts=self._facts, family_checked=self._checked)

    def set_policy(self, policy):
        self.policy = scoped_policy.Policy(policy)

    def read_from(self, recorded):
        if not isinstance(recorded, list):
            raise Refused("invalid family read journal")
        self.replaying = recorded

    def _facts(self, via):
        if self.replaying is None:
            return sorted(self.policy.grounds)
        if len(self.reads) >= len(self.replaying):
            raise Refused("unrecorded family query during replay")
        read = self.replaying[len(self.reads)]
        _fields(read, "requested present")
        if not isinstance(read["present"], list) or any(not isinstance(f, list) or len(f) != 3
                or any(type(n) is not int or n < 0 for n in f) for f in read["present"]):
            raise Refused("invalid receiving fact footprint")
        # Reconstruct this particular past attempt. Facts absent then may
        # be paid now. Every positive read still needs local replay authority.
        facts = [tuple(f) for f in read["present"]]
        for fact in facts:
            if fact not in self.policy.grounds:
                raise Refused("scoped replay lacks ground " + json_words.dumps(fact))
        return facts

    def _checked(self, requested, present):
        read = _copy({"requested": requested, "present": present})
        if self.replaying is not None and not _same(self.replaying[len(self.reads)], read):
            raise Refused("the reached family asks for different evidence")
        self.reads.append(read)

    def _allowed(self, action, sender, receiver, operation, binding):
        entry = scoped_policy.grant(action, sender, receiver, operation, binding)
        if not self.policy.allow(self.kernel, entry, action, sender, receiver, operation, binding):
            raise Refused("scoped grant refused: " + json_words.dumps(entry))
        self.grants.append(entry)
        return True

    def _deliver(self, sender, receiver, kind, words):
        transit = super()._deliver(sender, receiver, kind, words)
        self.transits.append([kind, asdict(transit)])
        return transit

    def observations(self):
        observations = {"grants": self.grants, "transits": self.transits}
        if self.replaying is not None and len(self.replaying) != len(self.reads):
            raise Refused("extra family observations in the archived turn")
        if self.reads:
            observations["family_reads"] = self.reads
        self.grants, self.transits, self.reads, self.replaying = [], [], [], None
        return observations


def _vat(fabric, address):
    if not isinstance(address, list) or len(address) != 2:
        raise Refused("expected logical vat and branch")
    return fabric.vat(*address)


def _boot(kernel, source, policy, *, read_from=None):
    _fields(source, "setup client")
    if not isinstance(source["setup"], list):
        raise Refused("expected a sequence of lexical setup turns")
    fabric = _ReplayFabric(kernel, policy)
    if read_from is not None:
        fabric.read_from(read_from)
    handles = {}

    def links(names):
        if not isinstance(names, dict) or not all(isinstance(alias, str) and isinstance(name, str)
                                                 and name in handles for alias, name in names.items()):
            raise Refused("unbound operation in the image")
        return {alias: handles[name] for alias, name in names.items()}

    for event in source["setup"]:
        if not isinstance(event, dict):
            raise Refused("invalid lexical setup turn")
        if event.get("kind") == "run":
            _fields(event, "kind at source values links as")
            vat = _vat(fabric, event["at"])
            handle = vat.evaluate(event["source"], values=event["values"], operations=links(event["links"]))
        elif event.get("kind") == "send":
            _fields(event, "kind from to handle as")
            if not isinstance(event["handle"], str) or event["handle"] not in handles:
                raise Refused("unknown scoped export")
            handle = fabric.transfer(_vat(fabric, event["from"]), _vat(fabric, event["to"]), handles[event["handle"]])
        else:
            raise Refused("unknown lexical setup turn")
        name = event["as"]
        if not isinstance(name, str) or not name or name in handles or not isinstance(handle, (Operation, Binding)):
            raise Refused("each setup turn must export a handle with a fresh image name")
        handles[name] = handle
    client = source["client"]
    _fields(client, "at program values links")
    session = _vat(fabric, client["at"]).start(OperationProgram.from_source(client["program"]),
                                               values=client["values"], operations=links(client["links"]))
    return fabric, session, _copy({"status": "started", **fabric.observations()})


def _pending(session):
    return [asdict(frame.via) for frame in session.frames if frame.via is not None]


def _step(fabric, session, edition=None, *, trace_book=(), origins=None, revision=0, parked=None):
    if session.done is not None:
        raise Refused("the captured client has already returned")
    event = session.step() if edition is None else session.step(edition=edition)
    if isinstance(event, Invocation):
        status = "asked"
    elif isinstance(event, FamilyWait):
        status = "family-wait"
    elif isinstance(event, CallReceipt):
        status = "answered"
    elif isinstance(event, Completion):
        status = "done"
    else:
        raise Refused("unknown result of scoped program step")
    turn = {"status": status, "event": asdict(event), "pending": _pending(session), **fabric.observations()}
    if origins is not None and status == "answered":
        from .scoped_warrant_receipt import attach
        attach(event, origins, trace_book, parked, revision)
        turn["family_origins"] = origins
    if edition is not None:
        turn["edition"] = edition
    return _copy(turn)


def start_turn(kernel, source, live_policy):
    source = _copy(source)
    fabric, _, boot = _boot(kernel, source, live_policy)
    image = {"format": "scoped-call/1", "source": source, "boot": boot, "turns": []}
    policy, receipt = fabric.policy.settlement()
    return image, _copy(boot), policy, receipt


def start(kernel, source, live_policy):
    image, observed, _, _ = start_turn(kernel, source, live_policy)
    return image, observed


def _restore(kernel, image, policy, trace_book=()):
    _fields(image, "format source boot turns")
    if image["format"] != "scoped-call/1" or not isinstance(image["turns"], list):
        raise Refused("unknown scoped call image")
    if not isinstance(image["boot"], dict):
        raise Refused("malformed scoped setup receipt")
    fabric, session, boot = _boot(kernel, image["source"], policy,
                                  read_from=image["boot"].get("family_reads", []))
    if not _same(boot, image["boot"]):
        raise Refused("scoped setup receipts disagree with the archived source")
    for index, saved in enumerate(image["turns"]):
        if not isinstance(saved, dict):
            raise Refused("malformed scoped turn")
        fabric.read_from(saved.get("family_reads", []))
        observed = _step(fabric, session, saved.get("edition"), trace_book=trace_book,
                         origins=saved.get("family_origins"), revision=index,
                         parked=image["turns"][index - 1] if index else None)
        if not _same(observed, saved):
            raise Refused(f"scoped call receipts disagree at turn {index}")
    return fabric, session


def verify(kernel, image, replay_policy, *, trace_book=()):
    """Check the source, full ordered wire traffic and each suspended ancestor."""
    _restore(kernel, image, replay_policy, trace_book)


def advance_turn(kernel, image, replay_policy, live_policy, *, edition=None, cut_grounds=(), trace_book=(), origins=None):
    fabric, session = _restore(kernel, image, replay_policy, trace_book)
    fabric.set_policy(live_policy)
    fabric.policy.grounds.update(map(tuple, cut_grounds))
    turn = _step(fabric, session, edition, trace_book=trace_book, origins=origins,
                 revision=len(image["turns"]), parked=image["turns"][-1] if image["turns"] else None)
    successor = dict(image, turns=[*image["turns"], turn])
    policy, receipt = fabric.policy.settlement()
    return successor, _copy(turn), policy, receipt


def advance(kernel, image, replay_policy, live_policy):
    successor, observed, _, _ = advance_turn(kernel, image, replay_policy, live_policy)
    return successor, observed


def edit_client(kernel, image, program, replay_policy, *, trace_book=()):
    """Install a different waiting caller over the exact same issued events.

    The setup and source of every installed operation, including the active
    method, stay pinned. The client may change its body at its original
    interface. Replay compares the whole public traffic, open calls and grants.
    """
    _restore(kernel, image, replay_policy, trace_book)
    current = image["source"]["client"]
    old = OperationProgram.from_source(current["program"])
    new = OperationProgram.from_source(program)
    if (old.input_types != new.input_types or old.operation_types != new.operation_types
            or old.result_type != new.result_type):
        raise Refused("the edited client changes its declared interface")
    client = dict(current, program=new.source())
    edited = dict(image, source=dict(image["source"], client=client))
    _restore(kernel, edited, replay_policy, trace_book)
    return edited
