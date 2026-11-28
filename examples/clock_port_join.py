"""Resolve a cross-screen probe at a saved cut, then reopen the joined view offline."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionResidentBackend import CheckedResidentMachine
from runtime.clock_ports import ClockPorts
from runtime.clock_view import ClockView
from runtime.clock_view_join import ProbeDebt, ScopedView, join_views
from runtime.interaction_machine import reply_words


def run():
    charts = (ClockPorts([[11], [22]]), ClockPorts([[11, 22]]))
    scopes = ((11,), (22,))
    captures = [[ClockView.project(chart, chart.names, inputs=s, visible=s).capture()
                 for s in scopes] for chart in charts]
    assert captures[0] == captures[1]
    sides = [ScopedView.open(image, inputs=s, visible=s) for image, s in zip(captures[0], scopes)]
    debt = join_views(*sides)
    assert debt == ProbeDebt(11, 22)

    receipts = []
    with CheckedResidentMachine() as machine:
        for chart in charts:
            # Mount a branch of the same starting cut for the experiment.
            # The losing branch never consumes the two portable views.
            branch = chart.mount(machine.exchange)
            ticket = branch.ticket("receiver")
            assert branch.consume(reply_words(ticket, debt.probe), ticket, "event")
            receipts.append([debt.probe, debt.visible, debt.visible not in branch.offer[3::2]])

    # The remote branches have closed. Replaying one tagged bit suffices to
    # derive the reverse reaction, 22 settling (or preserving) 11, as well.
    remaining = []
    for chart, answer in zip(charts, receipts):
        restored = join_views(*sides, [json.loads(json.dumps(answer))])
        assert restored == ClockView.project(chart, chart.names, inputs=chart.names, visible=chart.names)
        remaining.append(restored.fire(22).offer())
    assert remaining == [(11,), ()]
    return {"local_views": captures[0], "answers_from_native_branches": receipts,
            "offline_offers_after_22": remaining}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
