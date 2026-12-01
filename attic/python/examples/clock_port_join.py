"""Resolve a cross-screen probe at a saved cut, then reopen the joined view offline."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.clock_ports import ClockPorts
from runtime.clock_probe_receipt import check_probe, read_probe
from runtime.clock_view import ClockView
from runtime.clock_view_join import ProbeDebt, ScopedView, join_views
from runtime.interaction_machine import reply_words
from runtime.interaction_package import ResidentPackage
from runtime.vat import Refused


def run():
    charts = (ClockPorts([[7], [11], [22]]), ClockPorts([[7], [11, 22]]))
    scopes = ((11,), (22,))
    captures = [[ClockView.project(chart, chart.names, inputs=s, visible=s).capture()
                 for s in scopes] for chart in charts]
    assert captures[0] == captures[1]
    sides = [ScopedView.open(image, inputs=s, visible=s) for image, s in zip(captures[0], scopes)]
    debt = join_views(*sides)
    assert debt == ProbeDebt(11, 22)

    receipts, packages, grants, refusals = [], [], [], []
    with CheckedResidentMachine() as machine:
        for chart in charts:
            current = chart.mount(machine.exchange)
            initial = (current.pc, (*current.offer, 7, 0))
            ticket = current.ticket("receiver")
            assert current.consume(reply_words(ticket, 7), ticket, "event")
            opts = {"entry": 0, "resident": chart.resident(), "wires": []}
            package = ResidentPackage.capture(current, opts)
            packages.append(ResidentPackage.from_words(package.words()))
            grants.append([initial, (current.pc, (*current.offer, debt.probe, 0))])
            receipts.append(read_probe(package, debt, machine.exchange, allowed=grants[-1]))
            assert current.offer[3::2] == (11, 22)

        for package, grant, reply in zip(packages, grants, receipts):
            assert check_probe(package, debt, reply, machine.exchange, allowed=grant) == reply
        for package, grant, reply in ((packages[1], grants[1], receipts[0]),
                                      (packages[0], grants[0][:1], receipts[0]),
                                      (packages[0], grants[0][1:], receipts[0])):
            try:
                check_probe(package, debt, reply, machine.exchange, allowed=grant)
            except Refused as refusal:
                refusals.append(str(refusal))
            else:
                raise AssertionError("wrong branch or revoked receiving grant supplied a clock answer")

    # The remote branches have closed. Replaying one tagged bit suffices to
    # derive the reverse reaction, 22 settling (or preserving) 11, as well.
    remaining = []
    for chart, answer in zip(charts, receipts):
        restored = join_views(*sides, [json.loads(json.dumps(answer))])
        assert restored == ClockView.project(chart, (11, 22), inputs=(11, 22), visible=(11, 22))
        remaining.append(restored.fire(22).offer())
    assert remaining == [(11,), ()]
    return {"local_views": captures[0], "answers_from_native_branches": receipts,
            "offline_offers_after_22": remaining, "refused_at_receiving_cut": refusals}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
