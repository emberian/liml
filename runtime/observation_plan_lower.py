"""Build a finite adversary certificate for a lower bound on observation depth."""
from collections import deque
from functools import cache

from calculus.notation import nat, sequence


def lower_evidence(width: int, rows: list[list[int]], present: list[int], depth: int) -> list[list[int]]:
    """Certify that every legal plan needs at least `depth` reads in the worst case.

    World w answers column k with bit k of w. At a cut, a leaf may choose a
    common rank or refuse when every live row is empty. A certificate entry
    [d, mask, *worlds] chooses, for each splitting column k, a child where
    d-1 reads still cannot suffice. At d=0 the checker can inspect the rows
    directly. Depth zero always has an empty certificate on a valid table.
    """
    nat(width)
    nat(depth)
    count = len(sequence(rows, "admission table"))
    if not count or count & (count - 1) or count.bit_length() - 1 != width:
        raise ValueError("one admission row is required for every Boolean assignment")
    table = [frozenset(map(nat, sequence(row, "admission row"))) for row in rows]
    support = tuple(map(nat, sequence(present, "present worlds")))
    if any(w >= count for w in support) or any(a >= b for a, b in zip(support, support[1:])):
        raise ValueError("present worlds must be in range and strictly increasing")
    if depth == 0:
        return []
    if depth > width:
        raise ValueError("reading all columns suffices")

    @cache
    def counterplay(budget, worlds):
        # None means that a lawful plan exists within this budget.
        # For m distinct live masks, a distinguishing column shrinks each
        # child to at most m-1 masks. Any singleton can issue or refuse.
        if budget >= len(worlds) - 1:
            return None
        smallest = min((table[w] for w in worlds), key=len)
        if smallest:
            if any(all(rank in table[w] for w in worlds) for rank in smallest):
                return None
        elif not any(table[w] for w in worlds):
            return None
        if budget == 0:
            return 0, ()

        mask = 0
        children = []
        for column in range(width):
            bit = 1 << column
            no = tuple(w for w in worlds if not w & bit)
            if not no or len(no) == len(worlds):
                continue
            if counterplay(budget - 1, no) is not None:
                children.append(no)
                continue
            yes = tuple(w for w in worlds if w & bit)
            if counterplay(budget - 1, yes) is None:
                return None
            mask |= bit
            children.append(yes)
        return mask, tuple(children)

    # A failed trial of the false child can leave memoized subgames that do
    # not belong to the final adversary. Only follow its selected edges.
    root = depth - 1, support
    try:
        if counterplay(*root) is None:
            raise ValueError("a legal observation plan fits below the requested depth")
        frontier = deque([root])
        seen = {root}
        evidence = []
        while frontier:
            budget, worlds = frontier.popleft()
            mask, children = counterplay(budget, worlds)
            if children:
                evidence.append([budget, mask, *worlds])
            if budget > 1:
                for child in children:
                    key = budget - 1, child
                    if key not in seen:
                        seen.add(key)
                        frontier.append(key)
        return evidence
    finally:
        counterplay.cache_clear()
