"""Compare two refoliations of a saved instrument reading by probing live clock ports."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionResidentBackend import CheckedResidentMachine
from cake.replay import native_worker
from candle.common import prove, verify
from runtime.clock_ports import ClockPorts
from runtime.clock_view import ClockView
from runtime.clock_regrade import INPUTS, RegradeRefused, regrade
from runtime.language import NativeKernel
from runtime.interaction_machine import reply_words


def probe(resident, name):
    ticket = resident.ticket("receiver")
    return resident.consume(reply_words(ticket, name), ticket, "event")


def source(enabled, fiber):
    return {"inputs": dict(INPUTS), "operations": {}, "result": ["Pair", "Bool", "Nat"],
            "body": {"return": {"pair": [enabled, fiber]}}}


def run():
    # The same earlier event can feed different clock programs. Its theorem
    # says that 88 satisfies case 41. It makes no assertion about future ports.
    old = {"scope": [71, 19], "cases": [[41, [88]]]}
    theorem = prove(**old, witness=88)
    old_event = verify(**old, witness=88, certificate=theorem)
    split = ClockPorts([[11], [22], [31, 32], [43]])
    merged = ClockPorts([[11, 22], [31, 32], [43]])
    renamed = ClockPorts([[43], [31, 32], [22], [11]])
    with CheckedResidentMachine() as machine:
        residents = [chart.mount(machine.exchange) for chart in (split, merged)]
        assert residents[0].offer == residents[1].offer
        for hidden in (32, 31, 43):
            reactions = [probe(resident, hidden) for resident in residents]
            assert reactions[0] == reactions[1]  # 31 is already retired by 32.
        kernel = NativeKernel(native_worker())
        armed = residents[0].offer[3::2]
        assert armed == (11, 22)
        inputs, visible = [22, 99], [11]
        # This resident can rename all fibers and expose a fresh independent port.
        name, group = {"param": "name"}, {"param": "fiber"}
        rename = source({"if": [{"param": "known"}, {"param": "armed"}, True]},
                        {"if": [{"param": "known"}, {"add": [group, 10]}, 77]})
        grown = regrade(kernel, rename, split, armed, fresh=[99], inputs=inputs, visible=visible)
        landing = grown.chart.mount(machine.exchange, name="grown", armed=grown.armed)
        assert landing.offer[3::2] == (11, 22, 99)
        assert probe(landing, 99) and landing.offer[3::2] == (11, 22)
        # Coalescing 22 into 11's fiber has an observer-visible effect here.
        coalesce = source({"param": "armed"}, {"if": [{"eq": [name, 22]}, 0, group]})
        try:
            regrade(kernel, coalesce, split, armed, inputs=inputs, visible=visible)
        except RegradeRefused as refusal:
            assert (refusal.word, refusal.port) == ((22,), 11)
        else:
            raise AssertionError("merging two live one-shot fibers passed the receiving observation")

        witness = split.separating_probe(split.names, merged, merged.names, inputs=inputs, visible=visible)
        assert witness == ((22,), 11)
        views = [ClockView.project(chart, chart.names, inputs=inputs, visible=visible)
                 for chart in (split, merged, renamed)]
        assert views[0].capture() == views[2].capture()
        assert views[0].offer() == views[1].offer() == (11,)
        restored = [ClockView.open(json.loads(json.dumps(view.capture()))) for view in views[:2]]
        assert [view.fire(22).offer() for view in restored] == [(11,), ()]
        assert split.separating_probe(split.names, renamed, renamed.names,
                                     inputs=split.names, visible=split.names) is None
        for event in witness[0]:
            assert all(probe(resident, event) for resident in residents)
        offered = [resident.offer[3::2] for resident in residents]
        assert offered == [(11,), ()]
        # The same source now regrades an already settled 22. No allowed input
        # at this cut can use 22 to change 11.
        later = regrade(kernel, coalesce, split, residents[0].offer[3::2], inputs=inputs, visible=visible)
        assert later.armed == (11,)
        accepted = [probe(resident, witness[1]) for resident in residents]
        assert accepted == [True, False]
    return {"old_reading": {"value": 88, "stamp": 19, "candle_event": old_event},
            "probe": list(witness[0]), "remaining_offers": offered, "accepts_next_11": accepted,
            "projected_views": [view.capture() for view in views[:2]],
            "new_landing": grown.armed, "coalescing_after_probe": later.armed}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
