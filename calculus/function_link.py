"""Link lexical frame slots and relative cuts to ordinary opcode 33 phases."""
from calculus.notation import nat


def _map_tree(tree, map_ref, tail):
    """Map each address and graft tail at every leaf (cf_join and cfl_map)."""
    root = [None]
    pending = [(tree, root, 0)]
    while pending:
        node, parent, slot = pending.pop()
        match node:
            case [0]:
                parent[slot] = tail
            case [1, ref, action, rest]:
                linked = [1, map_ref(ref), action, None]
                parent[slot] = linked
                pending.append((rest, linked, 3))
            case [2, ref, field, value, yes, no]:
                linked = [2, map_ref(ref), field, value, None, None]
                parent[slot] = linked
                pending.append((no, linked, 5))
                pending.append((yes, linked, 4))
            case _:
                raise ValueError("expected a conversion function script tree")
    return root[0]


def join_tree(tree, tail):
    return _map_tree(tree, lambda ref: ref, tail)


def rebase_value(value, offset):
    """Move a value into an appended pool, including code in its lexical environment."""
    offset = nat(offset)

    def move_ref(ref):
        match ref:
            case [0, depth]:
                return [0, nat(depth)]
            case [1, slot]:
                return [1, offset + nat(slot)]
            case _:
                raise ValueError("expected a relative cut or a captured frame slot")

    def move_term(term):
        match term:
            case [0, index]:
                return [0, index]
            case [1, domain, body]:
                return [1, domain, move_term(body)]
            case [2 | 6 as tag, left, right]:
                return [tag, move_term(left), move_term(right)]
            case [3, tree]:
                return [3, _map_tree(tree, move_ref, [0])]
            case [4, ref]:
                return [4, move_ref(ref)]
            case [5, address, action]:
                return [5, move_term(address), action]
            case [7, address, field, word, yes, no]:
                return [7, move_term(address), field, word, move_term(yes), move_term(no)]
            case _:
                raise ValueError("expected a conversion function term")

    def move_value(item):
        match item:
            case [0, tree]:
                return [0, _map_tree(tree, move_ref, [0])]
            case [1, ref]:
                return [1, move_ref(ref)]
            case [2, domain, body, env]:
                return [2, domain, move_term(body), [move_value(v) for v in env]]
            case _:
                raise ValueError("expected a conversion function value")

    return move_value(value)


def _phase(ref, live, pool):
    match ref:
        case [0, depth]:
            depth = nat(depth)
            return depth if depth < live else depth + pool
        case [1, slot]:
            if nat(slot) >= pool:
                raise ValueError("captured frame slot is outside the function pool")
            return live + slot
        case _:
            raise ValueError("expected a relative cut or a captured frame slot")


def decode_ref(depth, live, pool):
    """Recover the source address of a native phase at the given live prefix."""
    depth, live, pool = nat(depth), nat(live), nat(pool)
    if depth < live:
        return [0, depth]
    if depth < live + pool:
        return [1, depth - live]
    return [0, depth - pool]


def linked_rows(tree, n, m):
    """Return native rows and their source references, with one live length per arm."""
    live, pool = nat(n), nat(m)
    if not live:
        raise ValueError("linking needs a current frame")
    rows, refs = [], []
    pending = [("visit", tree, live)]
    while pending:
        task = pending.pop()
        match task:
            case ("visit", [0], _):
                continue
            case ("visit", [1, ref, action, rest], live):
                rows.append([0, _phase(ref, live, pool), *action])
                refs.append(list(ref))
                pending.append(("visit", rest, live + 1))
            case ("visit", [2, ref, field, word, yes, no], live):
                guard = len(rows)
                rows.append([1, _phase(ref, live, pool), field, word])
                refs.append(list(ref))
                pending.append(("else", guard, no, live))
                pending.append(("visit", yes, live))
            case ("else", guard, no, live):
                jump = len(rows)
                rows[guard].append(jump - guard)
                rows.append([2])
                refs.append(None)
                pending.append(("join", jump))
                pending.append(("visit", no, live))
            case ("join", jump):
                rows[jump].append(len(rows) - jump - 1)
            case _:
                raise ValueError("expected a conversion function script tree")
    return rows, refs


def link_tree(tree, n, m):
    return linked_rows(tree, n, m)[0]
