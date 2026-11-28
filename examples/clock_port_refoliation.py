"""Compare two refoliations of a saved instrument reading by probing live clock ports."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionResidentBackend import CheckedResidentMachine
from candle.common import prove, verify
from runtime.clock_ports import ClockPorts
from runtime.interaction_machine import reply_words


def probe(resident, name):
    ticket = resident.ticket("receiver")
    return resident.consume(reply_words(ticket, name), ticket, "event")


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
        inputs, visible = [22], [11]
        witness = split.separating_probe(split.names, merged, merged.names, inputs=inputs, visible=visible)
        assert witness == ((22,), 11)
        assert split.separating_probe(split.names, renamed, renamed.names,
                                     inputs=split.names, visible=split.names) is None
        for event in witness[0]:
            assert all(probe(resident, event) for resident in residents)
        offered = [resident.offer[3::2] for resident in residents]
        assert offered == [(11,), ()]
        accepted = [probe(resident, witness[1]) for resident in residents]
        assert accepted == [True, False]
    return {"old_reading": {"value": 88, "stamp": 19, "candle_event": old_event},
            "probe": list(witness[0]), "remaining_offers": offered, "accepts_next_11": accepted}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
