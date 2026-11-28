"""Borrow the day desk's proof and ask the night yard for its one new successor.

Run with python3 examples/repairing_dispatch.py. The two trusted vats exchange
word events. The receiving station retains replay authority and checks the
repaired certificate on its own native CakeML worker.
"""
from contextlib import ExitStack
from pathlib import Path
import sys
from uuid import uuid4

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from cake.interactionNetBackend import CheckedRouting
from cake.interactionResidentBackend import CheckedResidentMachine
from examples.installed_dispatch import INGRESS, NIGHT_SERVICE, SOCKET, WITNESSED, settle
from examples.mounted_dispatch import DESKS, DISPATCH, allow
from runtime import json_words
from runtime.interaction_contract import InteractionContract
from runtime.interaction_install import Lease, Registry, Request, Target
from runtime.interaction_machine import reply_words
from runtime.interaction_net import InteractionNet
from runtime.vat import Refused

DAY = (70, 1, 2, 501, 1, 500, 0)
NIGHT = (71, 1, 2, 501, 1, 500, 0)
SLEEPER = (81, 0, 1, 502, 1)
SERVICE = InteractionContract((
    ((DAY, (1, 0)),),
    ((SLEEPER, (2,)),),
    ((DAY, (1, 0)), (NIGHT, (1, 0))),
))
ASK, CONFIRM = 1, 2


def packet(kind, handle, pairs):
    return (kind, handle, len(pairs), *(word for pair in pairs for word in pair))


def unpack(kind, words):
    if len(words) < 3 or words[0] != kind or len(words) != 3 + 2 * words[2]:
        raise Refused("malformed repair message")
    return words[1], tuple(zip(words[3::2], words[4::2]))


def station(origin, wire, authority, routing, machine):
    net = InteractionNet(allow, origin=origin, admission=routing, machine=machine)
    net.mount("desk", DESKS, wires=[wire])
    for name in (INGRESS, "button", "questions", "answers"):
        net.source(name, "words", mode="event")
    net.source("arrival", "words")
    for channel in ("questions", "answers"):
        net.node(channel + "/mailbox", "react", kind="words")
        net.connect(channel, channel + "/mailbox")
    registry = Registry(net, authority)
    registry.open(SOCKET, "desk", ingress=INGRESS, signal="arrival", event="button", contract=SERVICE)
    settle(registry)
    net.publish("button", reply_words(net.value(SOCKET), 501, [4]))
    settle(registry)
    return registry


def send(sender, receiver, channel, words):
    """Forward one published occurrence through the recipient's own route gate."""
    port = channel + "/mailbox"
    sender.net.publish(channel, words)
    settle(sender)
    cursor, payload = sender.net.reading(port)
    previous = receiver.net.cursor(port)
    if previous is not None and cursor <= previous:
        raise Refused("this occurrence was already delivered")
    receiver.net.reply(receiver.net.route(port), cursor, payload)
    settle(receiver)
    if receiver.net.reading(port) != (cursor, words):
        raise Refused("the receiving mailbox did not admit this occurrence")
    return receiver.net.reading(port)[1]


class ReceivingOffice:
    def __init__(self, expected, approved_rows):
        self.expected = expected
        self.approved_rows = approved_rows
        self.questions = {}
        self.grants = {}

    def __call__(self, req):
        if req.package.words() != self.expected:
            return False
        return Lease.issue(req, self.approved_rows, extra_pairs=self.grants.pop(req, ()))

    def ask(self, reg, debt):
        envelope = debt.delivery
        if debt.status != "needs-evidence" or envelope not in reg.pending(SOCKET):
            raise Refused("the station has no such deferred obligation")
        target, package, relation = Target.unpack(envelope.value)
        req = Request(target, envelope.route, envelope.cursor, package, relation)
        if req.target != reg.cut(SOCKET):
            raise Refused("the deferred installation belongs to an earlier cut")
        handle = uuid4().int
        self.questions[handle] = (req, envelope, debt.missing)
        return packet(ASK, handle, debt.missing)

    def accept(self, reg, message):
        handle, rows = unpack(CONFIRM, message)
        entry = self.questions.get(handle)
        if entry is None:
            return False
        req, envelope, missing = entry
        if rows != missing:
            return False
        del self.questions[handle]
        if req.target != reg.cut(SOCKET) or envelope not in reg.pending(SOCKET):
            return False
        self.grants[req] = rows
        return True


def confirm(yard, offered_package, question):
    handle, missing = unpack(ASK, question)
    if yard.capture(yard.active(SOCKET)) != offered_package:
        raise Refused("the night desk has moved since it offered this package")
    certified = yard.certificate(SOCKET)
    if any(pair not in certified.relation for pair in missing):
        raise Refused("the night yard cannot establish this successor")
    return packet(CONFIRM, handle, missing)


def submit(reg, package, borrowed):
    reg.net.publish(INGRESS, reg.request(SOCKET, package, witness=borrowed))
    debt, = settle(reg)
    return debt


def run(routing, receiver_machine, donor_machine):
    yard = station("night-yard", NIGHT_SERVICE, lambda _: False, routing, donor_machine)
    package = yard.capture(yard.active(SOCKET))
    office = ReceivingOffice(package.words(), WITNESSED)
    reg = station("central", DISPATCH, office, routing, receiver_machine)
    borrowed = reg.certificate(SOCKET)
    first = submit(reg, package, borrowed)
    second = submit(reg, package, borrowed)
    assert first.missing == second.missing == ((1, 2),)
    assert (1, 2) not in borrowed.relation and first.delivery.cursor != second.delivery.cursor

    fork_office = ReceivingOffice(package.words(), WITNESSED)
    branch = reg.fork("outstation", allow, fork_office, machine_cut={"desk": WITNESSED})
    old_fork_requests = [o.status for o in branch.retry(SOCKET)]
    assert old_fork_requests == ["stale", "stale"]
    fork_debt = submit(branch, package, branch.certificate(SOCKET))
    fork_office.ask(branch, fork_debt)

    # Two deliveries on the same station, socket, world, generation, and
    # package. The reply is solicited for the second delivery only.
    earlier = send(reg, yard, "questions", office.ask(reg, first))
    late_response = confirm(yard, package, earlier)
    asked = send(reg, yard, "questions", office.ask(reg, second))
    response = confirm(yard, package, asked)
    delivered = send(yard, reg, "answers", response)
    foreign = send(yard, branch, "answers", response)
    foreign_accepted = fork_office.accept(branch, foreign)
    accepted = office.accept(reg, delivered)
    duplicate_accepted = office.accept(reg, delivered)
    assert accepted and not duplicate_accepted and not foreign_accepted
    unrepaired, repaired = reg.retry(SOCKET)
    assert unrepaired.status == "needs-evidence" and unrepaired.delivery == first.delivery
    assert repaired.status == "installed" and repaired.delivery == second.delivery
    late = send(yard, reg, "answers", late_response)
    late_accepted = office.accept(reg, late)
    assert not late_accepted
    stale, = reg.retry(SOCKET)
    assert stale.status == "stale" and reg.receipts(SOCKET) == (second.delivery,)

    # Execute the repaired edge. Only the night desk reaches platform 71.
    reg.net.publish("arrival", reply_words(reg.net.value(SOCKET), 502, [2]))
    settle(reg)
    reached = reg.certificate(SOCKET)
    assert reached.root == second.missing[0] and reg.net.value(SOCKET)[0] == 71
    return dict(carried=borrowed.relation, missing=second.missing,
                confirmed=unpack(CONFIRM, delivered)[1], retry=[unrepaired.status, repaired.status],
                other_delivery=stale.status, fork_inherited=old_fork_requests,
                late_reply_accepted=late_accepted, fork_reply_accepted=foreign_accepted,
                repaired_cut=reached.root, platform=reg.net.value(SOCKET)[0])


if __name__ == "__main__":
    with ExitStack() as workers:
        routing = workers.enter_context(CheckedRouting())
        central = workers.enter_context(CheckedResidentMachine())
        yard = workers.enter_context(CheckedResidentMachine())
        print(json_words.dumps(run(routing, central.exchange, yard.exchange), indent=2))
