"""Replay the prefix that invalidates a presently satisfied clock equation."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.word_worker import WordWorker
from runtime import finite_clock_guard, finite_clock_readback, json_words
from runtime.presented_clock import PresentedClock


def run():
    # A exchanges 0 and 1, B exchanges 1 and 2. Ask whether inserting A
    # preserves the readback at every cut where the client may ask again.
    chart = PresentedClock(3, [[1, 0, 2], [0, 2, 1]], [])
    laws = [[[1], []]]
    identity, exchange = [0, 1, 2], [1, 0, 2]
    with WordWorker("clockPartitionWorker", "CLOCK_PARTITION_WORKER", [37, 1]) as worker:
        assert finite_clock_readback.admits(worker, chart, chart, exchange, exchange, [1], [1])
        always = finite_clock_guard.check(worker, chart, chart, identity, laws)
        now = finite_clock_guard.check(worker, chart, chart, exchange, laws)
    assert always["holds"] and not now["holds"]
    failure = now["counterexample"]
    assert failure["prefix"] and failure["left"] != failure["right"]
    return {"equations": laws, "identity": always, "exchange": now}


if __name__ == "__main__":
    print(json_words.dumps(run(), indent=2))
