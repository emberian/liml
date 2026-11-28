"""Obtain or check a join answer against an owner-approved, replayed clock branch."""

from .clock_view_join import ProbeDebt
from .interaction_machine import reply_words
from .interaction_package import ResidentPackage, replay_rows
from .vat import Refused


def read_probe(package, debt, exchange, *, allowed):
    """Check a hypothetical input on an independent branch of the receiving cut.

    The owner supplies a package from its clock compiler and grants in that
    package's native control space. A grant covers the complete proposed
    message, including the offer against which the probe is addressed.
    """
    if not isinstance(package, ResidentPackage) or not isinstance(debt, ProbeDebt):
        raise Refused("a clock experiment needs an anchored resident and a probe")
    if any(type(n) is not int or n < 0 for n in (debt.probe, debt.visible)):
        raise Refused("a clock experiment needs natural port names")
    grants = replay_rows(allowed)
    branch = package.restore("clock-probe", exchange, allowed=grants)
    if branch.offer[1] != 1 or any(branch.offer[4::2]):
        raise Refused("the approved clock cut must offer zero-field events")
    if debt.visible not in branch.offer[3::2]:
        raise Refused("the display is no longer lit at the approved clock cut")
    message = (*branch.offer, debt.probe, 0)
    if (branch.pc, message) not in grants:
        raise Refused("the receiving cut does not permit this clock experiment")
    ticket = branch.ticket("clock-probe")
    old = branch.offer
    accepted = branch.consume(reply_words(ticket, debt.probe), ticket, "event")
    if accepted != (debt.probe in old[3::2]):
        raise Refused("a clock branch disagrees with its offered inputs")
    if (branch.offer[:2] != old[:2] or any(branch.offer[4::2])):
        raise Refused("the clock experiment reached an incompatible display")
    return (debt.probe, debt.visible, debt.visible not in branch.offer[3::2])


def check_probe(package, debt, claimed, exchange, *, allowed):
    """Return an admitted answer only if the receiving cut reproduces the claimed bit."""
    if (not isinstance(debt, ProbeDebt) or not isinstance(claimed, (list, tuple)) or len(claimed) != 3
            or any(type(n) is not int for n in claimed[:2]) or type(claimed[2]) is not bool
            or tuple(claimed[:2]) != (debt.probe, debt.visible)):
        raise Refused("the claimed clock observation answers another question")
    actual = read_probe(package, debt, exchange, allowed=allowed)
    if actual != tuple(claimed):
        raise Refused("the claimed clock observation fails on the receiving branch")
    return actual
