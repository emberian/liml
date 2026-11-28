"""Capture an interrupted lexical call by its reproducible source and receipts.

One image owns its isolated collection of logical vats. Replay interprets their
code and reruns the native expression/answer checks against a fresh local net.
Only the store publishes a step. Policy arguments always belong to that store.
"""
from dataclasses import asdict

from . import json_words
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


def _address(address):
    return [address.vat, address.branch]


def _policy(policy):
    _fields(policy, "default exceptions")
    if type(policy["default"]) is not bool or not isinstance(policy["exceptions"], list):
        raise Refused("invalid receiving policy")
    keys = set()
    for entry in policy["exceptions"]:
        if not isinstance(entry, list) or len(entry) != 5 or not isinstance(entry[0], str):
            raise Refused("invalid scoped grant")
        _, sender, receiver, operation, binding = entry
        parts = [(sender, 2), (receiver, 2), (operation, None)]
        if binding is not None:
            parts.append((binding, None))
        for value, length in parts:
            if (not isinstance(value, list) or (length is not None and len(value) != length)
                    or not value or any(type(n) is not int or n < 0 for n in value)):
                raise Refused("invalid scope or word in receiving policy")
        keys.add(json_words.dumps(entry))
    return policy["default"], keys


def validate_policy(policy):
    """Validate a local authority before installing a branch or opening a transaction."""
    _policy(policy)


class _ReplayFabric(OperationFabric):
    def __init__(self, kernel, policy):
        self.grants = []
        self.transits = []
        self.set_policy(policy)
        super().__init__(kernel, authorize=self._allowed)

    def set_policy(self, policy):
        self.default, self.exceptions = _policy(policy)

    def _allowed(self, action, sender, receiver, operation, binding):
        entry = [action, _address(sender), _address(receiver), list(operation.words()),
                 list(binding.words()) if binding is not None else None]
        if self.default == (json_words.dumps(entry) in self.exceptions):
            raise Refused("scoped grant refused: " + json_words.dumps(entry))
        self.grants.append(entry)
        return True

    def _deliver(self, sender, receiver, kind, words):
        transit = super()._deliver(sender, receiver, kind, words)
        self.transits.append([kind, asdict(transit)])
        return transit

    def observations(self):
        observations = {"grants": self.grants, "transits": self.transits}
        self.grants, self.transits = [], []
        return observations


def _vat(fabric, address):
    if not isinstance(address, list) or len(address) != 2:
        raise Refused("expected logical vat and branch")
    return fabric.vat(*address)


def _boot(kernel, source, policy):
    _fields(source, "setup client")
    if not isinstance(source["setup"], list):
        raise Refused("expected a sequence of lexical setup turns")
    fabric = _ReplayFabric(kernel, policy)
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


def _step(fabric, session):
    if session.done is not None:
        raise Refused("the captured client has already returned")
    event = session.step()
    if isinstance(event, Invocation):
        status = "asked"
    elif isinstance(event, CallReceipt):
        status = "answered"
    elif isinstance(event, Completion):
        status = "done"
    else:
        raise Refused("unknown result of scoped program step")
    return _copy({"status": status, "event": asdict(event), "pending": _pending(session), **fabric.observations()})


def start(kernel, source, live_policy):
    source = _copy(source)
    _, _, boot = _boot(kernel, source, live_policy)
    image = {"format": "scoped-call/1", "source": source, "boot": boot, "turns": []}
    return image, _copy(boot)


def _restore(kernel, image, policy):
    _fields(image, "format source boot turns")
    if image["format"] != "scoped-call/1" or not isinstance(image["turns"], list):
        raise Refused("unknown scoped call image")
    fabric, session, boot = _boot(kernel, image["source"], policy)
    if not _same(boot, image["boot"]):
        raise Refused("scoped setup receipts disagree with the archived source")
    for index, saved in enumerate(image["turns"]):
        if not _same(_step(fabric, session), saved):
            raise Refused(f"scoped call receipts disagree at turn {index}")
    return fabric, session


def verify(kernel, image, replay_policy):
    """Check the source, full ordered wire traffic and each suspended ancestor."""
    _restore(kernel, image, replay_policy)


def advance(kernel, image, replay_policy, live_policy):
    fabric, session = _restore(kernel, image, replay_policy)
    fabric.set_policy(live_policy)
    turn = _step(fabric, session)
    successor = dict(image, turns=[*image["turns"], turn])
    return successor, _copy(turn)


def edit_client(kernel, image, program, replay_policy):
    """Install a different waiting caller over the exact same issued events.

    The setup and source of every installed operation, including the active
    method, stay pinned. The client may change its body at its original
    interface. Replay compares the whole public traffic, open calls and grants.
    """
    _restore(kernel, image, replay_policy)
    current = image["source"]["client"]
    old = OperationProgram.from_source(current["program"])
    new = OperationProgram.from_source(program)
    if (old.input_types != new.input_types or old.operation_types != new.operation_types
            or old.result_type != new.result_type):
        raise Refused("the edited client changes its declared interface")
    client = dict(current, program=new.source())
    edited = dict(image, source=dict(image["source"], client=client))
    _restore(kernel, edited, replay_policy)
    return edited
