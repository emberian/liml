"""Finite safety games on charted receiving cuts. Ordinals name local moves."""

from collections import defaultdict, deque

from calculus.notation import nat, sequence


def _bit(value):
    if type(value) is not bool:
        raise ValueError("expected a Boolean cut observation")
    return value


def _parse(states, charts):
    nodes = []
    for state in sequence(states, "chart game states"):
        kind, safe, actions = sequence(state, "chart game state", 3)
        if nat(kind) > 3:
            raise ValueError("unknown chart game role")
        moves = []
        for action in sequence(actions, "chart game actions"):
            consent, following = sequence(action, "chart game action", 2)
            successors = [nat(t) for t in sequence(following, "chart game successors")]
            if any(t >= len(states) for t in successors) or len(set(successors)) != len(successors):
                raise ValueError("invalid or repeated chart game successor")
            moves.append((_bit(consent), successors))
        if kind < 2 and moves:
            raise ValueError("terminal chart game node has actions")
        nodes.append((kind, _bit(safe), moves))

    base, fibers = defaultdict(list), defaultdict(list)
    for generator, edges in enumerate(sequence(charts, "chart generators"), 1):
        targets, permutations = {}, {}
        for edge in sequence(edges, "chart rows"):
            s, t, perm = sequence(edge, "chart row", 3)
            if nat(s) >= len(nodes) or nat(t) >= len(nodes) or s in targets:
                raise ValueError("invalid or repeated chart source")
            targets[s] = t
            permutations[s] = [nat(b) for b in sequence(perm, "chart action permutation")]
        if len(set(targets.values())) != len(targets):
            raise ValueError("chart is not injective on states")
        for s, t in targets.items():
            source, dest, perm = nodes[s][2], nodes[t][2], permutations[s]
            if nodes[s][:2] != nodes[t][:2] or len(perm) != len(source) or sorted(perm) != list(range(len(dest))):
                raise ValueError("chart changes role/safety or fails to biject the named actions")
            base[s].append(t)
            base[t].append(s)
            for a, b in enumerate(perm):
                grant, successors = source[a]
                granted, images = dest[b]
                if (grant != granted or any(x not in targets for x in successors)
                        or {targets[x] for x in successors} != set(images)):
                    raise ValueError("chart changes a receiving grant or an action's possible successors")
                fibers[s, a].append(((t, b), generator))
                fibers[t, b].append(((s, a), -generator))
    return nodes, base, fibers


def _components(vertices, neighbors):
    """Each orbit is discovered once; the first vertex is its representative."""
    component, members = {}, {}
    for root in vertices:
        if root in component:
            continue
        queue = deque([root])
        component[root] = root
        group = []
        while queue:
            v = queue.popleft()
            group.append(v)
            for u in neighbors(v):
                if u not in component:
                    component[u] = root
                    queue.append(u)
        members[root] = group
    return component, members


def _moving_loop(fibers, state, action):
    start = (state, action)
    prior, queue = {start: None}, deque([start])
    while queue:
        v = queue.popleft()
        for u, generator in fibers[v]:
            if u in prior:
                continue
            prior[u] = v, generator
            if u[0] == state:
                word, endpoint = [], u
                while u != start:
                    u, step = prior[u]
                    word.append(step)
                return {"moves_to": endpoint[1], "word": word[::-1]}
            queue.append(u)
    raise RuntimeError("noncoherent chart orbit has no moving loop at the claimed state")


def analyze(states, charts):
    """Synthesize the greatest safe region and explain first removal from it.

    A positive generator digit follows its listed chart; a negative digit
    follows its inverse. Losing ranks start at one and decrease under every
    counterplay step in the losing certificate.
    """
    nodes, base, fibers = _parse(states, charts)
    representatives, _ = _components(range(len(nodes)), base.__getitem__)
    names = [(s, a) for s, (_, _, actions) in enumerate(nodes) for a in range(len(actions))]
    orbit, lifts = _components(names, lambda p: (q for q, _ in fibers[p]))
    coherent = {r for r, pairs in lifts.items() if len({s for s, _ in pairs}) == len(pairs)}
    enabled = []
    predecessors, rank, work = defaultdict(list), {}, deque()
    for s, (role, safe, actions) in enumerate(nodes):
        choices = {a for a, (grant, succ) in enumerate(actions) if grant and succ
                   and (role != 3 or orbit[s, a] in coherent)}
        enabled.append(choices)
        for a in choices:
            for t in actions[a][1]:
                predecessors[t].append((s, a))
        if not safe or role == 0 or role >= 2 and not choices:
            rank[s] = 1
            work.append(s)

    remaining = [set(choices) for choices in enabled]
    while work:
        t = work.popleft()
        for s, a in predecessors[t]:
            if s in rank or a not in remaining[s]:
                continue
            remaining[s].remove(a)
            if nodes[s][0] == 2 or not remaining[s]:
                rank[s] = rank[t] + 1
                work.append(s)

    winning = [s for s in range(len(nodes)) if s not in rank]
    policy = {}
    for s in winning:
        if nodes[s][0] == 3 and s == representatives[s]:
            a = min(remaining[s])
            policy.update(lifts[orbit[s, a]])

    losses = []
    for s in sorted(rank):
        role, safe, actions = nodes[s]
        reasons = []
        if not safe or role == 0:
            reasons.append({"reason": "unsafe" if not safe else "refused"})
        elif role == 2:
            if not enabled[s]:
                reasons.append({"reason": "no-environment-move"})
            else:
                a, t = next((a, t) for a in sorted(enabled[s]) for t in actions[a][1]
                            if t in rank and rank[t] < rank[s])
                reasons.append({"reason": "opponent", "action": a, "successor": t})
        else:
            if not actions:
                reasons.append({"reason": "no-resident-move"})
            for a, (grant, succ) in enumerate(actions):
                if not grant:
                    reason = {"reason": "denied"}
                elif not succ:
                    reason = {"reason": "empty-outcomes"}
                elif orbit[s, a] not in coherent:
                    reason = {"reason": "moved", **_moving_loop(fibers, s, a)}
                else:
                    t = next(t for t in succ if t in rank and rank[t] < rank[s])
                    reason = {"reason": "opponent", "successor": t}
                reasons.append(dict(reason, action=a))
        losses.append({"state": s, "rank": rank[s], "reasons": reasons})
    return {"winning": winning, "policy": [[s, policy[s]] for s in sorted(policy)],
            "ranks": [[s, rank[s]] for s in sorted(rank)], "losses": losses}


def _losing_action(s, a, reason, nodes, fibers, ranks):
    if not isinstance(reason, dict) or type(reason.get("action")) is not int or reason["action"] != a:
        return False
    grant, successors = nodes[s][2][a]
    tag = reason.get("reason")
    if tag == "denied":
        return not grant
    if tag == "empty-outcomes":
        return not successors
    if tag == "opponent":
        t = reason.get("successor")
        return type(t) is int and grant and t in successors and t in ranks and ranks[t] < ranks[s]
    if tag == "moved" and isinstance(reason.get("word"), list):
        position = (s, a)
        for signed in reason["word"]:
            if type(signed) is not int or not signed:
                return False
            position = next((dest for dest, g in fibers[position] if g == signed), None)
            if position is None:
                return False
        other = reason.get("moves_to")
        return type(other) is int and position == (s, other) and a != other
    return False


def check_loss_report(states, charts, certificate):
    """Replay each claimed refusal, hostile outcome or chart loop at its source action."""
    try:
        nodes, _, fibers = _parse(states, charts)
        ranks = {nat(s): nat(r) for s, r in certificate["ranks"]}
        losses = certificate["losses"]
        unseen = set(ranks)
        for report in losses:
            s, r = nat(report["state"]), nat(report["rank"])
            if s not in unseen or s >= len(states) or ranks[s] != r or not r:
                return False
            unseen.remove(s)
            role, safe, moves = nodes[s]
            reasons = sequence(report["reasons"], "loss reasons")
            if not safe or role == 0:
                if reasons != [{"reason": "unsafe" if not safe else "refused"}]:
                    return False
            elif role == 2:
                if not any(consent and following for consent, following in moves):
                    if reasons != [{"reason": "no-environment-move"}]:
                        return False
                else:
                    if len(reasons) != 1 or reasons[0].get("reason") != "opponent":
                        return False
                    a = nat(reasons[0]["action"])
                    if a >= len(moves) or not _losing_action(s, a, reasons[0], nodes, fibers, ranks):
                        return False
            elif role == 3 and not moves:
                if reasons != [{"reason": "no-resident-move"}]:
                    return False
            elif (role != 3 or len(reasons) != len(moves)
                  or not all(_losing_action(s, a, reason, nodes, fibers, ranks)
                             for a, reason in enumerate(reasons))):
                return False
        return not unseen and len(ranks) == len(certificate["ranks"])
    except (KeyError, TypeError, ValueError, AttributeError):
        return False


def solve(kernel, states, charts):
    """Validate the synthesis against the compiled HOL4 game certificate checker."""
    from .chart_safety_native import ChartSafetyWorker, check_native
    result = analyze(states, charts)
    # The vat's scalar kernel and its chart-game checker have separate protocols.
    checked = (kernel.check(states, charts, result) if isinstance(kernel, ChartSafetyWorker)
               else check_native(states, charts, result))
    if not checked:
        raise ValueError("the native chart safety checker rejected the synthesized certificate")
    if not check_loss_report(states, charts, result):
        raise ValueError("the chart game refusal report did not replay")
    return result
