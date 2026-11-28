"""Synthesize a receiving resident against correlated, adaptively requested environment facts."""
from functools import lru_cache
from calculus.notation import fields, nat
from calculus import section_strategy as program
from . import clock_section, environment_store, environment_witness, observation_arena, section_repair
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .observation_strategy import synthesize
from .operation_program import OperationCursor
from .vat import Refused


KIND = "section-repair-strategy/1"
RESOLVE = (("Pair", "Nat", clock_section.PAIR), section_repair.RESOLVED)
OPS = {**section_repair.OPS, "inspect": ("Nat", "Bool")}


def _predicate(kernel, guard, old, new):
    """Close the receiver's hop reads and branch on shared fact addresses reached by source."""
    start, routes = section_repair.open_admission(kernel, guard, old, new)
    known = {}
    def follow(cursor):
        cursor = section_repair.walk_hops(kernel, cursor, routes)
        if not isinstance(cursor, OperationCursor):
            return cursor.value
        atom = cursor.call.argument
        if atom in known:
            return follow(cursor.resume(kernel, known[atom]))
        known[atom] = False
        no = follow(cursor.resume(kernel, False))
        known[atom] = True
        yes = follow(cursor.resume(kernel, True))
        del known[atom]
        return no if no == yes else (atom, no, yes)
    return follow(start)


def _atoms(tree, keys):
    if isinstance(tree, tuple):
        key, no, yes = tree
        keys.add(key)
        _atoms(no, keys)
        _atoms(yes, keys)


def _scope(stamp, kind, event):
    token = digest([KIND, stamp, kind, event])
    return [56, 3, *[int(token[i:i+16], 16) for i in range(0, 64, 16)]]


def _quote(kernel, saved, observations):
    keys, guards = set(), []
    for case, old, guard in saved:
        predicates = [_predicate(kernel, guard, old, new) for new in observations]
        for tree in predicates:
            _atoms(tree, keys)
        guards.append((case, predicates))
    atoms = sorted(keys)
    shift = {key: i for i, key in enumerate(atoms)}
    valuations = 1 << len(atoms)
    # A bit at index v means valuation v (not atom v) satisfies this predicate.
    # Construct each shared truth column once, including non-prefix address tests.
    all_worlds = (1 << valuations) - 1
    @lru_cache(maxsize=None)
    def column(key):
        width = 1 << shift[key]
        return (all_worlds // ((1 << width) + 1)) << width
    @lru_cache(maxsize=None)
    def truth(tree):
        if type(tree) is bool:
            return all_worlds if tree else 0
        key, no, yes = tree
        values = column(key)
        return (truth(no) & ~values) | (truth(yes) & values)
    cases = [(case, [truth(t) for t in predicates]) for case, predicates in guards]
    accepted = [all_worlds] * len(observations)
    for _, bits in cases:
        accepted = [current & verdict for current, verdict in zip(accepted, bits)]
    ranked = [[rank for rank, bits in enumerate(accepted) if (bits >> v) & 1] for v in range(valuations)]
    plan = synthesize(atoms, ranked)
    # DAG terminals may be shared by several paths. Its Candle statement must
    # hold on every valuation reaching it, regardless of which path was taken.
    paths = {plan["root"]: all_worlds}
    leaves = {}
    for index in reversed(range(len(plan["nodes"]))):
        region = paths.get(index, 0)
        if not region:
            continue
        node = plan["nodes"][index]
        if "ranks" in node:
            rows = [[case, [i for i, t in enumerate(bits) if region & ~t == 0]] for case, bits in cases]
            leaves[str(index)] = rows
        else:
            yes = column(node["ask"])
            for branch, subset in (("yes", region & yes), ("no", region & ~yes)):
                child = node[branch]
                paths[child] = paths.get(child, 0) | subset
    return plan, leaves


def publish(store, req):
    fields(req, ["op", "root", "current", "position", "obligations"])
    root, pos = nat(req["root"]), nat(req["position"])
    target, basis, saved, offers = section_repair.open_cohort(store, req, OPS)
    observations = [section_repair._observation(target, index, row) for index, row in offers]
    plan, leaves = _quote(store.kernel, saved, observations)
    tokens = [[i, row[2]] for i, row in offers]
    stamp = int(digest([KIND, store.world, root, digest(target), req["obligations"], pos, tokens, plan, leaves]), 16)
    item = {"kind": KIND, "world": store.world, "root": root, "owner": target["owner"], "stamp": stamp,
            "current": target["root"], "position": pos, "obligations": req["obligations"], "basis": basis,
            "plan": plan, "candidates": tokens, "leaves": leaves}
    # Every positive terminal must be payable in the current Candle profile.
    for index in leaves:
        if plan["nodes"][int(index)]["ranks"]:
            _claim(item, "choose", int(index))
    with store.transaction():
        observation_arena._current(store, target["owner"])
        environment_witness.insert(store, item)
    return item


def _at(store, spec):
    item = observation_arena.at_root(store, nat(spec["world"]), nat(spec["root"]), KIND)
    observation_arena._current(store, item["owner"])
    return item


def _claim(item, method, event):
    nat(event)
    nodes = item["plan"]["nodes"]
    if method == "inspect" and any(node.get("ask") == event for node in nodes):
        cases = [[event, [0, 1]]]
    elif method == "choose" and event < len(nodes) and nodes[event].get("ranks"):
        cases = item["leaves"][str(event)]
    else:
        raise Refused("the strategy does not issue that question")
    return environment_witness.claim({"scope": _scope(item["stamp"], method, event), "cases": cases})


def require(store, row):
    pin = fields(row["strategy_question"], ["world", "root", "method"])
    item = _at(store, pin)
    stamp, event = row["argument"]
    if stamp != item["stamp"] or packed(row["claim"]) != packed(_claim(item, pin["method"], event)):
        raise Refused("the witness belongs to a different strategy, atom or terminal")


def bind(store, graph, row, cache):
    fields(row, ["query", "section_strategy"])
    spec = fields(row["section_strategy"], ["world", "root"])
    name = row["query"]
    if not isinstance(name, str) or name not in graph.leaves or graph.signatures[name] != RESOLVE:
        raise Refused("a route resolution must return a selected physical ordinal and receipt")
    pin = nat(spec["world"]), nat(spec["root"])
    def read(argument):
        if pin not in cache:
            cache[pin] = _at(store, spec)
        item = cache[pin]
        stamp, (leaf, rank) = argument
        nodes = item["plan"]["nodes"]
        if stamp != item["stamp"] or leaf >= len(nodes) or "ranks" not in nodes[leaf]:
            raise Refused("the route resolution names a different strategy or terminal")
        if rank in nodes[leaf]["ranks"]:
            ordinal, token = item["candidates"][rank]
            answer = True, (ordinal, int(token, 16))
        else:
            answer = False, (0, 0)
        return LeafAnswer(answer, (*pin, stamp, leaf, rank))
    return name, read


def start(store, req):
    fields(req, ["op", "root", "branch", "donor", "query"], ["archive"])
    root, branch = nat(req["root"]), nat(req["branch"])
    donor = fields(req["donor"], ["world", "root"])
    nat(donor["world"])
    nat(donor["root"])
    pin = {"world": store.world, "root": root}
    item = _at(store, pin)
    stamp, plan = item["stamp"], item["plan"]
    cut = [{"query": "resolve", "section_strategy": pin},
           {"query": "step", "clock_section": {"world": store.world, "root": item["current"], "component": "step"}}]
    atoms = sorted({node["ask"] for node in plan["nodes"] if "ask" in node})
    choices = [i for i, node in enumerate(plan["nodes"]) if node.get("ranks")]
    for method, ids in (("inspect", atoms), ("choose", choices)):
        for event in ids:
            receipt = int(digest(["section-strategy-payment/1", store.world, branch, stamp, donor, method, event]), 16)
            cut.append({"query": method, "argument": [stamp, event], "root": receipt, "ask": donor,
                        "claim": _claim(item, method, event), "strategy_question": {**pin, "method": method}})
    if req["query"] not in ("select", "dispatch"):
        raise Refused("a section strategy can select a receipt or dispatch its first hop")
    argument = stamp if req["query"] == "select" else [stamp, item["position"]]
    launch = {"op": "start-environment-query", "branch": branch, "source": program.source(plan["nodes"], plan["root"]),
              "cut": cut, "query": req["query"], "argument": argument}
    if "archive" in req:
        launch["archive"] = req["archive"]
    return environment_store.handle(store, launch)
