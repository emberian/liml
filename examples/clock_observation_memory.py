"""Reopen a request at berth C with a stronger observer and an ordered alarm receipt."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.word_worker import WordWorker
from examples.scoped_operation import call, var
from runtime import finite_clock_readback, json_words
from runtime.clock_observation_memory import ObservationChart, ReadbackCut
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.presented_clock import PresentedClock


# Physical order is anchor, A, B, C, with the concealed bit false/true at each.
# Positive and inverse letters use the same tables for these two involutions.
CRANES = [[0, 1, 4, 5, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7, 4, 5]]
PROBE = [-2, 1]
C = 6


def resident():
    leg = ("Pair", "Nat", ("Pair", "Nat", "Bool"))

    def turn(at, generator, inverse):
        return {"pair": [var(at), {"pair": [generator, inverse]}]}

    body = call("upgrade", var("saved"), "restored",
                call("crane", turn("restored", 2, True), "first",
                     call("crane", turn("first", 1, False), "second",
                          call("alarm", var("second"), "reading", {"return": var("reading")}))))
    return OperationProgram.compile({"saved": "Nat"},
                                    {"upgrade": ("Nat", "Nat"), "crane": (leg, "Nat"), "alarm": ("Nat", "Bool")},
                                    "Bool", body)



def grown_ports(worker, old, wide, alarm):
    """Three old ports acquire a fourth, and two lawful full readbacks disagree there."""
    small = PresentedClock(3, [[1, 0, 2]], [])
    large = PresentedClock(4, [[1, 0, 2, 3], [0, 3, 2, 1]], [])
    embedding = list(range(small.size))
    for g in (1, -1):
        assert finite_clock_readback.admits(worker, large, small, embedding, embedding, [g], [g])
    old_rows = [0, 2, 4]
    maps = [old_rows + [6], old_rows + [7]]

    def open_at(route):
        return ReadbackCut(worker, old.chart, large, maps, [], route)

    def frontier(cut, observation, eligible=None):
        return [p for p in range(large.size) if cut.gate(observation, p, eligible)["status"] == "ask"]

    initial, forward, swapped = open_at([]), open_at([1, 2]), open_at([2, 1])
    unpaid = [frontier(cut, wide) for cut in (initial, forward, swapped)]
    assert unpaid == [[3], [1], [0]]
    assert frontier(forward, old) == []
    assert forward.gate(wide, 1) == {"status": "ask", "worlds": [0, 1]}
    assert forward.gate(wide, 1, [False, False]) == {"status": "empty"}
    clear = forward.consistent(worker, alarm, 1, PROBE, 0)
    assert clear == [True, False] and frontier(forward, wide, clear) == []
    paid = forward.gate(wide, 1, clear)
    assert paid == {"status": "ready", "key": C}
    return {"previous_rows": old_rows, "extended_maps": maps, "unpaid_before_motion": unpaid[0],
            "unpaid_after_1_2": unpaid[1], "unpaid_after_2_1": unpaid[2],
            "clear_worlds_after_1_2": clear, "paid_at_port_1": paid}


def run():
    kernel = NativeKernel()
    with WordWorker("clockPartitionWorker", "CLOCK_PARTITION_WORKER", [37, 1]) as worker:
        chart = ObservationChart(worker, 8, CRANES)
        at_a = [int(x // 2 == 1) for x in range(chart.size)]
        at_b = [int(x // 2 == 2) for x in range(chart.size)]
        alarm_bit = [int(a and x % 2) for x, a in enumerate(at_a)]
        old = chart.memory(at_a)
        both = chart.memory([2 * a + b for a, b in zip(at_a, at_b)])
        wide = chart.memory([2 * a + b for a, b in zip(at_a, alarm_bit)])
        alarm = chart.memory(alarm_bit)
        assert old.keys == both.keys == (0, 0, 2, 2, 4, 4, 6, 6)
        assert wide.keys == (0, 0, 2, 3, 4, 5, 6, 7)

        cursor = resident().cursor(kernel, {"saved": old.keys[C]})
        assert (cursor.call.operation, cursor.call.argument) == ("upgrade", C)

        def reopen(physical, word):
            # Buy a reading at one actual origin. On re-opening the archived
            # C key, only the word and its answer are available as evidence.
            value = alarm.after(worker, alarm.keys[physical], word)
            eligible = alarm.consistent(worker, word, value)
            outcome = old.widen(cursor.call.argument, wide, eligible)
            journal = {"word": word, "paid": value, "repair": outcome}
            if outcome["status"] != "ready":
                return journal
            current = cursor.resume(kernel, outcome["key"])
            moves = []
            while current.call.operation == "crane":
                key, (generator, reverse) = current.call.argument
                g = -generator if reverse else generator
                next_key = wide.advance_key(worker, key, [g])
                moves.append([key, g, next_key])
                current = current.resume(kernel, next_key)
            assert current.call.operation == "alarm"
            key = current.call.argument
            final = current.resume(kernel, bool(wide.readings[key] % 2))
            return dict(journal, moves=moves, returned=final.value)

        missing = old.widen(C, wide)
        anchor = old.widen(0, wide)
        derived = old.widen(C, both)
        separating = wide.distinguish(worker, *missing["positions"])
        clear, active = reopen(C, PROBE), reopen(C + 1, PROBE)
        swapped = reopen(C, list(reversed(PROBE)))
        assert missing == swapped["repair"] == {"status": "ask", "positions": [6, 7]}
        assert anchor == {"status": "ready", "key": 0} and derived == {"status": "ready", "key": C}
        assert clear["returned"] is False and active["returned"] is True
        assert separating["readings"][0] != separating["readings"][1]
        return {"old_keys": old.keys, "widened_keys": wide.keys, "anchor": anchor, "at_b_upgrade": derived,
                "missing": missing, "separating_probe": separating, "clear": clear, "active": active,
                "swapped_clear": swapped, "grown_ports": grown_ports(worker, old, wide, alarm)}


if __name__ == "__main__":
    print(json_words.dumps(run(), indent=2))
