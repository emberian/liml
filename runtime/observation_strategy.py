"""Synthesize an exact decision DAG for a finite relational Bool admission table."""

from functools import lru_cache

from calculus.notation import nat


def _numbers(values, name):
    if not isinstance(values, (tuple, list)):
        raise ValueError(f"{name} must be a sequence of natural numbers")
    numbers = tuple(map(nat, values))
    if any(a > b for a, b in zip(numbers, numbers[1:])):
        raise ValueError(f"{name} must be sorted")
    return numbers


def _split(rows, column):
    """Remove column i by taking alternate blocks of 2**i worlds."""
    width = 1 << column
    low, high = [], []
    for start in range(0, len(rows), 2 * width):
        low.extend(rows[start:start + width])
        high.extend(rows[start + width:start + 2 * width])
    return tuple(low), tuple(high)


def _uniform(rows):
    present = (row for row in rows if row is not None)
    common = set(next(present, ()))
    for admitted in present:
        if not common:
            break
        common.intersection_update(admitted)
    return sorted(common)


def _necessary_reads(rows, count):
    """A leaf at a live world must separate every live neighbor invalidating its answer."""
    witness = next(i for i, row in enumerate(rows) if row is not None)
    neighbors = [rows[witness ^ (1 << i)] for i in range(count)]
    neighbors = [row for row in neighbors if row is not None]
    if not rows[witness]:
        return sum(bool(row) for row in neighbors)
    return min(sum(rank not in other for other in neighbors) for rank in rows[witness])


def synthesize(atoms, outcomes):
    """Minimize worst-case single-atom truth reads at unit cost.

    Mask bit i is the answer for atoms[i]. A leaf exposes all ranks valid in
    every remaining world. A refusal leaf requires every such world to be
    empty. Uniform and possible are the sorted intersection and union;
    worldwise says that every world admits some rank.

    A nonterminal optimum is one plus the minimum over atoms of the worse
    child depth. Equal depths choose the smallest atom. A selected rank need
    only remain legal in the actual world; other legal ranks may differ.
    This solves the explicit finite table (2**n rows, up to 3**n partial
    assignments). It assumes stationary answers, and takes neither infinite
    tables nor weighted, noisy or dependent-cost queries as input.
    """
    return _synthesize(atoms, outcomes, partial=False)


def synthesize_partial(atoms, outcomes):
    """Synthesize over the admitted valuations of a paid observation history.

    None excludes a valuation. An empty list includes a valuation at which
    every candidate is refused. All summaries and read costs range over
    included valuations. An empty domain has inhabited=False, worldwise=True
    (universal quantification), empty rank lists, and a zero-read empty leaf.
    The total-table entry point requires an admission row for every mask.
    """
    return _synthesize(atoms, outcomes, partial=True)


def _synthesize(atoms, outcomes, *, partial):
    keys = _numbers(atoms, "atoms")
    if len(set(keys)) != len(keys):
        raise ValueError("atom keys must be distinct")
    if not isinstance(outcomes, (tuple, list)) or len(outcomes) != 1 << len(keys):
        raise ValueError("one admission row is required for every Bool assignment")
    table = tuple(None if partial and row is None else frozenset(_numbers(row, "admission row"))
                  for row in outcomes)
    has_exclusions = None in table

    @lru_cache(maxsize=None)
    def best(remaining, rows):
        if not any(rows) or _uniform(rows):
            return 0, None

        lower = max(1, _necessary_reads(rows, len(remaining)))
        if lower == len(remaining):
            return lower, remaining[0]  # Reading every atom attains the bound.

        splits = []
        for i, atom in enumerate(remaining):
            low, high = _split(rows, i)
            rest = remaining[:i] + remaining[i + 1:]
            if low == high:
                # Both answers leave exactly the same relation. Erase the read.
                return best(rest, low)
            if has_exclusions:
                # Knowing the domain already settles a fact with just one live side.
                if all(row is None for row in low):
                    return best(rest, high)
                if all(row is None for row in high):
                    return best(rest, low)
            splits.append((atom, rest, low, high))

        depth, choice = len(remaining) + 1, None
        for atom, rest, low, high in splits:
            low_depth, _ = best(rest, low)
            if low_depth + 1 >= depth:
                continue
            high_depth, _ = best(rest, high)
            cost = 1 + max(low_depth, high_depth)
            if cost < depth:
                depth, choice = cost, atom
                if depth == lower:
                    break
        return depth, choice

    nodes = []
    indices = {}

    @lru_cache(maxsize=None)
    def emit(remaining, rows):
        _, atom = best(remaining, rows)
        if atom is None:
            ranks = _uniform(rows)
            node, identity = {"ranks": ranks}, ("leaf", tuple(ranks))
        else:
            i = remaining.index(atom)
            rest = remaining[:i] + remaining[i + 1:]
            low, high = _split(rows, i)
            no = emit(rest, low)
            yes = emit(rest, high)
            node, identity = {"ask": atom, "no": no, "yes": yes}, ("ask", atom, no, yes)
        if identity not in indices:
            indices[identity] = len(nodes)
            nodes.append(node)
        return indices[identity]

    depth, _ = best(keys, table)
    root = emit(keys, table)
    # Each invocation has independent input. Release exponential memo tables
    # before a later store request allocates its own.
    best.cache_clear()
    emit.cache_clear()
    present = tuple(row for row in table if row is not None) if has_exclusions else table
    result = {"nodes": nodes, "root": root, "depth": depth, "uniform": _uniform(present),
              "worldwise": all(present), "possible": sorted(set().union(*present))}
    if partial:
        result["inhabited"] = bool(present)
    return result
