"""Native operations on a sealed causal history, checked statements and a live grant."""

if __package__:
    from .history_extension import prior_ranks
else:
    from history_extension import prior_ranks


def _nat(n):
    return type(n) is int and n >= 0


def _flat(rows, width):
    if any(not isinstance(row, (list, tuple)) or len(row) != width or
           not all(_nat(value) for value in row) for row in rows):
        raise ValueError(f"expected rows of {width} natural numbers")
    return [value for row in rows for value in row]


def clock_cut(kernel, level, ranks, edges):
    """Check the whole schedule, then select the inclusive cut in event order."""
    if not _nat(level):
        raise ValueError("expected a natural clock level")
    result = kernel.packet([9, level, len(ranks), len(edges), *_flat(ranks, 2), *_flat(edges, 2)])
    if result == [0]:
        raise ValueError("invalid foliation: ranks must define every edge with increasing time")
    if result[:1] != [1]:
        raise RuntimeError(f"unexpected clock response {result!r}")
    return result[1:]


def rerank(kernel, tape, rows, events, previous, level, edges):
    """Run the author's rank tape for each event, then check the proposed clock.

    The store supplies its previously accepted clock and the same history
    or an admitted extension. A newly born vertex starts on its base clock.
    'rows' are this author's admitted statements. Each event occupies a
    separate lexical binder when the custodian evaluates the rank expression.
    """
    prior = prior_ranks(events, previous)
    ranks = []
    for event in events:
        vertex, time = event["id"], event["time"]
        _, root, method, arg, _ = event["demand"]
        event_row = [vertex, time, event["site"], event["group"], prior[vertex],
                     root, method, arg]
        rank = kernel.evaluate([*rows, event_row], tape)
        ranks.append([vertex, rank])
    return ranks, clock_cut(kernel, level, ranks, edges)


def evidence_bits(kernel, demands, rows):
    """Mark exactly the demands met by an admitted statement from these rows."""
    result = kernel.packet([10, len(demands), len(rows), *_flat(demands, 5), *_flat(rows, 8)])
    if (result[:1] != [1] or len(result) != len(demands) + 1
            or any(bit not in (0, 1) for bit in result[1:])):
        raise RuntimeError(f"unexpected evidence response {result!r}")
    return [bool(bit) for bit in result[1:]]


def regraft_evidence(kernel, token, identity, quantifier, demands, rows):
    """Check a captured token's world, branch and key against the live ones, and fold the evidence.

    Return (1, bits) when the token names another world, branch or key, (4, bits)
    when the quantifier is not met and (0, bits) when it is. The grant epoch, the
    active bit and the target's version are decided by the store's worker. This
    packet repeats the token's epoch, sets the active bit and sends equal
    versions, so the kernel's answer does not depend on them.
    """
    if quantifier not in ("all", "any"):
        raise ValueError("regraft requires an all/any quantifier")
    stamps = _flat([token, [*identity, token[3]]], 4)
    result = kernel.packet([12, int(quantifier == "any"), *stamps, 1, 0, 0, len(demands), len(rows),
                            *_flat(demands, 5), *_flat(rows, 8)])
    if (len(result) != 2 + len(demands) or result[0] != 1 or result[1] not in (0, 1, 4)
            or any(bit not in (0, 1) for bit in result[2:])):
        raise RuntimeError(f"unexpected regraft response {result!r}")
    return result[1], [bool(bit) for bit in result[2:]]


def _projection(kernel, command, view, level, group, ranks, edges, events):
    if view not in ("cut", "leaf") or not _nat(level) or not _nat(group):
        raise ValueError("expected a cut/leaf view, natural level and group")
    catalog = [[event["id"], event["group"], *event["demand"]] for event in events]
    result = kernel.packet([*command, int(view == "leaf"), level, group, len(ranks), len(edges),
                            len(catalog), *_flat(ranks, 2), *_flat(edges, 2), *_flat(catalog, 7)])
    if result == [0]:
        raise ValueError("clock fiber requires a valid schedule and its event catalog")
    if result[:1] != [1] or (len(result) - 1) % 7:
        raise RuntimeError(f"unexpected clock fiber response {result!r}")
    return [result[i:i + 7] for i in range(1, len(result), 7)]


def clock_fiber(kernel, view, level, group, ranks, edges, events):
    """Project the named group at an inclusive cut or on a simultaneity leaf."""
    return _projection(kernel, [13], view, level, group, ranks, edges, events)


def clock_class(kernel, anchor, view, level, group, ranks, edges, events):
    """Return every visible member at the visible anchor's current rank."""
    if not _nat(anchor):
        raise ValueError("anchor must be a natural event ID")
    return _projection(kernel, [15, anchor], view, level, group, ranks, edges, events)


def _pack_cases(cases):
    frame = []
    for member, choices in cases:
        if not _nat(member) or not all(_nat(n) for n in choices):
            raise ValueError("case ID and accepted values must be naturals")
        frame.extend([member, len(choices), *choices])
    return frame


def common_witness(kernel, witness, certified_scope, current_scope, cases):
    """Check the certified cut and a single value against every current case."""
    if not _nat(witness) or not all(_nat(n) for n in (*certified_scope, *current_scope)):
        raise ValueError("witness and scope entries must be naturals")
    result = kernel.packet([14, witness, len(certified_scope), len(current_scope),
                            *certified_scope, *current_scope, len(cases), *_pack_cases(cases)])
    if len(result) != 2 or result[0] != 1 or result[1] not in range(4):
        raise RuntimeError(f"unexpected common-witness response {result!r}")
    return result[1]


def transport_mask(kernel, witness, archive, target):
    """Mark current contracts covered by a checked archive for this witness."""
    if not _nat(witness):
        raise ValueError("witness must be a natural number")
    result = kernel.packet([16, witness, len(archive), len(target),
                            *_pack_cases(archive), *_pack_cases(target)])
    if result == [0]:
        raise ValueError("archived case does not accept this witness")
    if (result[:1] != [1] or len(result) != len(target) + 1
            or any(bit not in (0, 1) for bit in result[1:])):
        raise RuntimeError(f"unexpected transport response {result!r}")
    return [bool(bit) for bit in result[1:]]
