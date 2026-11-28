"""Synthesize a receiving resident against correlated, adaptively requested environment facts."""
from functools import lru_cache
from calculus.notation import fields, nat, sequence
from calculus import section_strategy as program
from . import clock_section, environment_store, environment_witness, observation_arena, section_repair
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .observation_strategy import synthesize
from .operation_program import OperationCursor, OperationProgram
from .language import decimal_text
from .vat import ExpiredCut, Refused


KIND = "section-repair-strategy/1"
RESOLVE = (("Pair", "Nat", clock_section.PAIR), section_repair.RESOLVED)
OPS = {**section_repair.OPS, "inspect": ("Nat", "Bool")}


def _predicate(kernel, guard, old, new):
    """Close the receiver's hop reads and branch on shared fact addresses reached by source."""
    start, routes = section_repair.open_admission(kernel, guard, old, new)
    return _read_tree(kernel, start, routes)


def _read_tree(kernel, start, routes):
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


def _quote(kernel, saved, observations, pull, preserved, births, assumed=False):
    # Historical constraints are predicates on the physical receiving environment,
    # and each becomes a separately visible premise of an accepted choice.
    keys, guards = set(), []
    for case, old, guard in saved:
        predicates = [pull(_predicate(kernel, guard, old, new), births.get(str(case), 0)) for new in observations]
        for tree in predicates:
            _atoms(tree, keys)
        guards.append((case, predicates))
    requirements = []
    for pin in preserved:
        condition = (pin["atom"], not pin["reading"], pin["reading"])
        tree = pull(condition, pin["from"])
        _atoms(tree, keys)
        requirements.append(tree)
        guards.append((pin["case"], [tree] * len(observations)))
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
    compatible = all_worlds
    for t in requirements:
        compatible &= truth(t)
    domain = {"observables": atoms, "total_worlds": valuations, "compatible_worlds": compatible.bit_count()}
    if assumed:
        from .observation_strategy import synthesize_partial
        if not compatible:
            raise Refused("the paid history has no compatible receiving world")
        domain["fixed"] = [[atom, bool(compatible & column(atom))] for atom in atoms
                           if not (compatible & column(atom)) or not (compatible & ~column(atom))]
        ranked = [row if (compatible >> i) & 1 else None for i, row in enumerate(ranked)]
        plan = synthesize_partial(atoms, ranked)
    else:
        plan = synthesize(atoms, ranked)
    # DAG terminals may be shared by several paths. Its Candle statement must
    # hold on every valuation reaching it, regardless of which path was taken.
    paths = {plan["root"]: compatible if assumed else all_worlds}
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
    return plan, leaves, domain


def publish(store, req):
    fields(req, ["op", "root", "current", "position", "obligations"])
    return _publish(store, req, [], [], [])


def _publish(store, req, itinerary, changes, preserved, sponsorship=None, births=None):
    root, pos = nat(req["root"]), nat(req["position"])
    target, basis, saved, offers = section_repair.open_cohort(store, req, OPS)
    observations = [section_repair._observation(target, index, row) for index, row in offers]
    births = {} if births is None else births
    pull = _interpret(store, itinerary)
    plan, leaves, domain = _quote(store.kernel, saved, observations, pull, preserved, births, sponsorship is not None)
    tokens = [[i, row[2]] for i, row in offers]
    identity = [KIND, store.world, root, digest(target), req["obligations"], pos, tokens, plan, leaves]
    if changes:
        identity.extend([itinerary, changes, preserved])
    if births:
        identity.append(births)
    if sponsorship is not None:
        identity.append(sponsorship)
    stamp = int(digest(identity), 16)
    item = {"kind": KIND, "world": store.world, "root": root, "owner": target["owner"], "stamp": stamp,
            "current": target["root"], "position": pos, "obligations": req["obligations"], "basis": basis,
            "plan": plan, "candidates": tokens, "leaves": leaves}
    if changes:
        item.update(itinerary=itinerary, changes=changes, preserved=preserved, domain=domain)
    # Every positive terminal must be payable in the current Candle profile.
    for index in leaves:
        if plan["nodes"][int(index)]["ranks"]:
            _claim(item, "choose", int(index))
    if births:
        item["births"] = births
    if sponsorship is not None:
        item["sponsorship"] = sponsorship
    with store.transaction():
        _current(store, item)
        environment_witness.insert(store, item)
    return item


INTERPRETATION = "section-observation-interpretation/1"


def publish_interpretation(store, req):
    fields(req, ["op", "root", "body"])
    code = OperationProgram.compile({"atom": "Nat"}, {"inspect": ("Nat", "Bool")}, "Bool", req["body"])
    item = {"kind": INTERPRETATION, "world": store.world, "root": nat(req["root"]), "program": code.source()}
    with store.transaction():
        environment_witness.insert(store, item)
    return item


def _interpret(store, itinerary):
    programs = []
    for root in itinerary:
        item = observation_arena.at_root(store, store.world, root, INTERPRETATION)
        programs.append(OperationProgram.from_source(item["program"]))

    @lru_cache(maxsize=None)
    def image(layer, atom):
        cursor = programs[layer].cursor(store.kernel, {"atom": atom})
        return _read_tree(store.kernel, cursor, {})

    @lru_cache(maxsize=None)
    def branch(test, no, yes):
        if type(test) is bool:
            return yes if test else no
        if no == yes:
            return no
        key, left, right = test
        return key, branch(left, no, yes), branch(right, no, yes)

    @lru_cache(maxsize=None)
    def step(tree, layer):
        if type(tree) is bool:
            return tree
        atom, no, yes = tree
        return branch(image(layer, atom), step(no, layer), step(yes, layer))

    def pull(tree, start):
        for layer in range(start, len(programs)):
            tree = step(tree, layer)
        return tree
    return pull


def refoliate(store, req):
    fields(req, ["op", "root", "previous", "via"], ["current", "position", "preserve", "extend"])
    previous = observation_arena.at_root(store, store.world, nat(req["previous"]), KIND)
    via = [nat(root) for root in sequence(req["via"], "observation interpretations")]
    gained = sequence(req.get("extend", []), "additional receiving continuations")
    if not via and not gained and "current" not in req:
        raise Refused("a new cut must name an observation program, additional continuation or receiving section")
    past = previous.get("itinerary", [])
    preserved = list(previous.get("preserved", []))
    old_labels = [nat(row["case"]) for row in [*previous["obligations"], *preserved]]
    new_labels = [nat(fields(row, ["case", "section", "position", "ordinal", "accept"])["case"]) for row in gained]
    if len(set(new_labels)) != len(new_labels) or set(old_labels).intersection(new_labels):
        raise Refused("a new continuation must have a fresh label at this cut")
    next_label = max(old_labels + new_labels) + 1
    for row in sequence(req.get("preserve", []), "historical Candle observations"):
        fields(row, ["atom", "receipt"])
        atom, receipt = nat(row["atom"]), nat(row["receipt"])
        expected = _claim(previous, "inspect", atom)
        answer = environment_witness.read(store, receipt, expected)
        constraint = {"atom": atom, "receipt": receipt, "from": len(past), "quote": previous["root"],
                      "reading": bool(answer.value), "origin": list(answer.origin), "case": next_label}
        preserved.append(constraint)
        next_label += 1
    change = {"previous": previous["root"], "stamp": previous["stamp"], "via": via}
    births = dict(previous.get("births", {}))
    if gained:
        change["added"] = new_labels
        births.update({str(case): len(past) + len(via) for case in new_labels})
    changes = [*previous.get("changes", []), change]
    target = {"root": req["root"], "position": req.get("position", previous["position"]),
              "current": req.get("current", previous["current"]), "obligations": previous["obligations"] + gained}
    return _publish(store, target, past + via, changes, preserved, births=births)


# The standing grant identifies exactly one admitted branch of the prior quote.
HISTORY_GRANT = int.from_bytes(b"liml/section-history/1", "big")


def _sponsor(store, ticket, fact):
    if not isinstance(ticket, dict) or ticket.get("world") != store.world:
        raise Refused("a conditional history needs a scoped sponsor in the receiving vat")
    observation_arena._current(store, {"branch": nat(ticket.get("branch")), "ticket": ticket})
    state = store.state(decimal_text(ticket["branch"]))
    if fact not in state["live_policy"].get("grounds", []):
        raise ExpiredCut("the sponsor has no grant for this historical interpretation")


def _current(store, item):
    observation_arena._current(store, item["owner"])
    if "sponsorship" in item:
        admission = item["sponsorship"]
        _sponsor(store, admission["ticket"], admission["fact"])


def admit(store, req):
    fields(req, ["op", "root", "previous", "sponsor"])
    root = nat(req["root"])
    before = observation_arena.at_root(store, store.world, nat(req["previous"]), KIND)
    if "sponsorship" in before or not before.get("preserved"):
        raise Refused("a conditional branch must interpret an ambient quotation with paid history")
    _current(store, before)
    fact = [HISTORY_GRANT, before["stamp"], root]
    _sponsor(store, req["sponsor"], fact)
    sponsor = {"previous": before["root"], "ticket": req["sponsor"], "fact": fact}
    inputs = {"root": root, "current": before["current"], "position": before["position"],
              "obligations": before["obligations"]}
    return _publish(store, inputs, before["itinerary"], before["changes"], before["preserved"], sponsor, before.get("births"))


def _at(store, spec):
    item = observation_arena.at_root(store, nat(spec["world"]), nat(spec["root"]), KIND)
    _current(store, item)
    return item


def check_consumed(store, state):
    reads = {(name, packed(arg)) for name, arg in state["result"]["reads"]}
    names = {q for q, _ in reads}
    seen = set()
    for row in state["cut"]:
        if not isinstance(row, dict) or row["query"] not in names:
            continue
        spec = row.get("section_strategy") or row.get("strategy_question")
        if spec is None or ("argument" in row and (row["query"], packed(row["argument"])) not in reads):
            continue
        pin = spec["world"], spec["root"]
        if pin not in seen:
            _at(store, spec)
            seen.add(pin)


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
    spec = fields(row["section_strategy"], ["world", "root"], ["method"])
    name, kind = row["query"], spec.get("method", "resolve")
    signatures = {"resolve": RESOLVE, "change": ("Nat", section_repair.HOP), "cut": ("Nat", section_repair.HOP),
                  "deduced": ("Nat", ("Pair", "Bool", "Bool"))}
    if (not isinstance(name, str) or not isinstance(kind, str) or name not in graph.leaves
            or graph.signatures[name] != signatures.get(kind)):
        raise Refused("the strategy method has the wrong type")
    pin = nat(spec["world"]), nat(spec["root"])
    def read(argument):
        if pin not in cache:
            cache[pin] = _at(store, spec)
        item = cache[pin]
        if kind == "deduced":
            if "sponsorship" not in item:
                raise Refused("a derived environmental fact needs a sponsored historical branch")
            fixed = dict(item["domain"]["fixed"])
            return LeafAnswer((argument in fixed, fixed.get(argument, False)), (*pin, item["stamp"], 2, argument))
        if kind in ("change", "cut"):
            path = item.get("itinerary", []) if kind == "change" else [c["previous"] for c in item.get("changes", [])]
            hop = (True, (pin[0], path[argument])) if argument < len(path) else (False, (0, 0))
            return LeafAnswer(hop, (*pin, item["stamp"], int(kind == "cut"), argument))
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
    fields(req, ["op", "root", "branch", "donor", "query"], ["archive", "observations"])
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
    owned = set()
    for row in sequence(req.get("observations", []), "live observation signals"):
        fields(row, ["atom", "signal"])
        atom = nat(row["atom"])
        if atom not in atoms or atom in owned:
            raise Refused("a live supplier must bind a distinct requested observable")
        owned.add(atom)
        cut.append({"query": "inspect", "argument": [stamp, atom], "signal": row["signal"]})
    for method, ids in (("inspect", [a for a in atoms if a not in owned]), ("choose", choices)):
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
