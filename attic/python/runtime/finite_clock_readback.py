"""Check a physical clock readback after finite, independently interpreted moves.

A readback maps receiving occurrences to source occurrences. The two
rosters may have different sizes and several receiving occurrences may
read the same source occurrence. Words use PresentedClock's signed,
one-based letters and run in chronological order. The opening map is the
archive's interpretation; each subsequent check takes the preceding map
as its premise.
"""
from calculus.notation import sequence
from .presented_clock import PresentedClock, _word


def _map(source, receiver, table):
    return [source.point(s) for s in sequence(table, "readback table", receiver.size)]


def propose(source, receiver, before, source_word, receiver_word):
    """Host proposal for source_leg ∘ before ∘ inverse(receiver_leg)."""
    before = _map(source, receiver, before)
    u = _word(source_word, source.letters)
    v = _word(receiver_word, receiver.letters)
    inverse = [-g for g in reversed(v)]
    return [source.follow(before[receiver.follow(d, inverse)], u) for d in range(receiver.size)]


def admits(worker, source, receiver, before, after, source_word, receiver_word):
    """Submit the graph square as a word equality on a *discrete* product.

    Product ordinal 2*(m*d+s)+b has receiving point d, source point s,
    sign bit b, and source roster size m. A map's graph flips the bit
    exactly where s is the image of d. The packet asks whether flipping
    before both moves equals flipping after them, at every product point.
    The host encodes the product. The translated clockPartitionWorker
    checks the signed words and the supplied singleton partition.
    """
    before, after = _map(source, receiver, before), _map(source, receiver, after)
    u, v = _word(source_word, source.letters), _word(receiver_word, receiver.letters)
    m, n = source.size, receiver.size

    def row(entry):
        return [entry(d, s, b) for d in range(n) for s in range(m) for b in (0, 1)]

    tables = [row(lambda d, s, b: 2 * (m * d + source.moves[g][s]) + b)
              for g in range(1, source.letters + 1)]
    tables.extend(row(lambda d, s, b: 2 * (m * receiver.moves[g][d] + s) + b)
                  for g in range(1, receiver.letters + 1))
    first_flip = len(tables) + 1
    for mapping in (before, after):
        tables.append(row(lambda d, s, b: 2 * (m * d + s) + (b ^ (s == mapping[d]))))

    shift = source.letters
    move = [*u, *(g + shift if g > 0 else g - shift for g in v)]
    equation = [[first_flip, *move], [*move, first_flip + 1]]
    size = 2 * m * n
    clock = PresentedClock(size, tables, [equation])
    reply = worker.exchange(clock.partition_packet({"classes": list(range(size)), "edges": []}))
    if reply not in ([0], [1]):
        raise RuntimeError("invalid clock partition verdict for a readback square")
    return reply == [1]


def advance(worker, source, receiver, before, source_word, receiver_word):
    after = propose(source, receiver, before, source_word, receiver_word)
    if not admits(worker, source, receiver, before, after, source_word, receiver_word):
        raise ValueError("the finite readback update failed its physical clock square")
    return after


def follow(worker, clock, start, word):
    """Check the motion of one physical point by viewing it as a map from Unit."""
    return advance(worker, clock, PresentedClock(1, [], []), [start], word, [])[0]
