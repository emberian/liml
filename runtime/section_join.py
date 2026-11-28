"""Wire the finite receiving view and paid supports to the clock merge worker."""
from cake.word_worker import WordWorker
from calculus.notation import nat
from .vat import Refused


class SplitFrustum(Refused):
    """The strict merge worker supplied opposite visibility in one class."""

    def __init__(self, representative, inside, outside):
        self.representative, self.inside, self.outside = representative, inside, outside
        super().__init__(f"the frustum splits class {representative} between visible point {inside} "
                         f"and hidden point {outside}")


def collect(labels, visible, mode, proof_count, rows):
    modes = ("any", "all", "strict")
    if mode not in modes:
        raise Refused("a section frustum uses any, all, or strict visibility")
    packet = [1, modes.index(mode), proof_count, len(labels), *labels,
              len(visible), *(int(bit) for bit in visible), len(rows)]
    for pos, truth, index in rows:
        packet.extend((nat(pos), int(truth), nat(index)))
    with WordWorker("clockMergeWorker", "CLOCK_MERGE_WORKER", [38, 1]) as checker:
        reply = checker.exchange(packet)
    if reply[:1] == [2] and len(reply) == 4:
        raise SplitFrustum(*reply[1:])
    if reply[:1] != [1] or len(reply) < 2:
        raise Refused("CakeML rejected the section labels, visibility or payment table")
    result, offset = [], 2
    for _ in range(reply[1]):
        if offset + 6 > len(reply):
            raise RuntimeError("incomplete merged clock class")
        rep, seen, count, selected, status, n = reply[offset:offset + 6]
        offset += 6
        end = offset + 3 * n
        if end > len(reply) or selected > 1 or status > 3:
            raise RuntimeError("invalid merged clock support")
        local = [reply[i:i + 3] for i in range(offset, end, 3)]
        result.append({"representative": rep, "visible": seen, "size": count, "selected": bool(selected),
                       "status": status + 1 if selected else 0, "rows": local})
        offset = end
    if offset != len(reply):
        raise RuntimeError("trailing words in merged clock support")
    return result
