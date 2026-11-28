"""Fork, transport and merge the part of a clock predicate paid for in actual runs."""
from calculus.notation import fields, nat, sequence
from . import clock_port, environment_history, environment_witness, observation_arena, section_join
from .capsule_store import digest
from .environment_queries import LeafAnswer
from .vat import Refused


KIND = "paid-clock-section/1"
PAIR = clock_port.PAIR
OPTION = ("Pair", "Bool", "Nat")
METHODS = {"status": ("Nat", "Nat"), "evidence": (PAIR, ("Pair", "Bool", ("Pair", "Bool", "Nat"))),
           "origin": (PAIR, ("Pair", "Bool", PAIR)), "origin-world": (PAIR, OPTION),
           "step": (("Pair", "Nat", PAIR), OPTION), "step-world": (("Pair", "Nat", PAIR), OPTION),
           "roster": ("Nat", OPTION), "seek": (PAIR, OPTION), "basis": (PAIR, OPTION),
           "reroute": (("Pair", "Nat", PAIR), ("Pair", "Bool", PAIR))}


def _port(store, root):
    return observation_arena.at_root(store, store.world, nat(root), clock_port.KIND)


def _view_key(store, view):
    # An explicit interpretation between different authored clocks is an input.
    # Identical permutation tables alone cannot establish that identity.
    stencil = observation_arena.at_root(store, view["world"], view["root"])
    charts = view.get("charts", list(range(len(stencil["charts"]))))
    return digest([stencil["world"], stencil["root"], digest(stencil), view["axis"], charts, view["equations"]])


def _original(port):
    for x, (position, bit) in enumerate(zip(port["images"], port["predicate_values"])):
        yield position, bit, {"kind": 0, "world": port["world"], "root": port["root"],
                              "occurrence": x, "route": [], "hops": []}


def _paid(store, port, grant):
    fields(grant, ["seal", "method"], ["cases"])
    root = nat(grant["seal"])
    _, graph, image = environment_history.open_seal(store, store.world, root)
    name = grant["method"]
    if not isinstance(name, str) or name not in graph.leaves or graph.signatures[name] != (PAIR, "Nat"):
        raise Refused("the selected purchase must be a stamped natural-valued primitive")
    wanted = None if "cases" not in grant else {nat(c) for c in sequence(grant["cases"], "granted paid classes")}
    found = set()
    stamp = int(digest(port), 16)
    for alias, argument, value, proof, origin in image.concluded_primitives():
        if alias != name or argument[0] != stamp:
            continue
        representative = argument[1]
        if wanted is not None and representative not in wanted:
            continue
        if len(origin) != 4 or origin[0] != store.world or origin[2] != 1:
            raise Refused("the sealed primitive has no local Candle witness receipt")
        _, claim = clock_port.obligation(port, representative)
        receipt = environment_witness.at_root(store, origin[1])
        checked = environment_witness.replay(receipt, claim)
        if checked.origin != origin or checked.value != value or value not in (0, 1):
            raise Refused("the archived proof differs from its original certified choice")
        found.add(representative)
        yield representative, bool(value), {"kind": 1, "world": store.world, "root": root, "method": alias,
                                           "occurrence": representative, "leaf": proof, "receipt": origin[1],
                                           "event": origin[3], "route": [], "hops": []}
    if wanted is not None and found != wanted:
        raise Refused("the query seal did not pay every requested class")


def _incoming(store, target_view, item):
    if isinstance(item, dict) and "transfer" in item:
        from . import clock_section_transfer
        fields(item, ["transfer"], ["along"])
        previous = clock_section_transfer.historical(store, nat(item["transfer"]))
    else:
        fields(item, ["section"], ["along"])
        previous = observation_arena.at_root(store, store.world, nat(item["section"]), KIND)
    before = previous["view"]
    ports = [nat(k) for k in sequence(item.get("along", []), "ordered clock ports")]
    journey = []
    for k in ports:
        port = _port(store, k)
        maps = port["comparison"]
        if (before != _view_key(store, port["source"]["before"]) or maps["class_failure"] is not None
                or maps["observable_square"] is not None):
            raise Refused("the section itinerary does not induce the named map on clock classes")
        before = _view_key(store, port["source"]["after"])
        journey.append(port["images"])
    if before != target_view:
        raise Refused("the incoming section terminates in a different clock")
    for c in previous["classes"]:
        for point, bit, token in c["rows"]:
            for mapping in journey:
                point = mapping[point]
            source = previous["proofs"][token]
            hops = source.get("hops", [[previous["world"], k] for k in source["route"]])
            yield point, bool(bit), dict(source, route=source["route"] + ports,
                                         hops=hops + [[store.world, k] for k in ports])


def publish(store, req):
    fields(req, ["op", "root", "port", "spends", "imports", "frustum"])
    root = nat(req["root"])
    port = _port(store, req["port"])
    if port["extension"]["status"] != "extends":
        raise Refused("the receiving port already contradicts its historical predicate")
    observation_arena._current(store, port["owner"])
    spec = port["source"]["after"]
    view = _view_key(store, spec)
    game = observation_arena.at_root(store, spec["world"], spec["root"])
    frame = fields(req["frustum"], ["resident", "mode"])
    visible = observation_arena.read_positions(store.kernel, game["occurrences"][spec["axis"]],
                                               port["owner"]["ticket"], frame["resident"], "Bool")
    payments = list(_original(port))
    for row in sequence(req["spends"], "sealed purchases"):
        payments.extend(_paid(store, port, row))
    for item in sequence(req["imports"], "incoming section itineraries"):
        payments.extend(_incoming(store, view, item))
    proofs, rows = {}, set()
    for pos, bit, proof in payments:
        token = digest(proof)
        if proofs.setdefault(token, proof) != proof:
            raise Refused("one proof address identifies different clock itineraries")
        rows.add((pos, bit, token))
    tokens = sorted(proofs)
    indices = {token: i for i, token in enumerate(tokens)}
    wire = sorted((p, v, indices[t]) for p, v, t in rows)
    classes = section_join.collect(port["new_classes"], visible, frame["mode"], len(tokens), wire)
    admitted = {}
    for c in classes:
        for row in c["rows"]:
            token = tokens[row[2]]
            admitted[token] = proofs[token]
            row[2] = token
    item = {"kind": KIND, "world": store.world, "root": root, "owner": port["owner"], "port": port["root"],
            "view": view, "source": {k: req[k] for k in ("spends", "imports", "frustum")},
            "labels": port["new_classes"], "classes": classes, "proofs": admitted}
    with store.transaction():
        observation_arena._current(store, item["owner"])
        environment_witness.insert(store, item)
    return item


def basis(proof):
    """The original paid observation before any subsequent clock itinerary."""
    return int(digest({k: v for k, v in proof.items() if k not in ("route", "hops")}), 16)


def selected_class(section, position):
    if nat(position) >= len(section["labels"]):
        raise Refused("route endpoint is outside the rooted clock")
    rep = section["labels"][position]
    return next(row for row in section["classes"] if row["representative"] == rep)


def basis_rows(section, cell, seed):
    return [(i, row) for i, row in enumerate(cell["rows"]) if basis(section["proofs"][row[2]]) == seed]


def route_obligation(previous, current, old_position, address):
    """Price only the available itineraries of the actual archived source proof."""
    pos, handle = sequence(address, "receiving route request", 2)
    token, seed = (nat(v) for v in sequence(handle, "saved proof handle", 2))
    past, future = selected_class(previous, old_position), selected_class(current, pos)
    original = next((ref for _, _, ref in past["rows"] if int(ref, 16) == token), None)
    if original is None or basis(previous["proofs"][original]) != seed:
        raise Refused("the original section did not expose the named proof and origin")
    eligible = [row[2] for _, row in basis_rows(current, future, seed)]
    if not eligible or original in eligible:
        raise Refused("the current section has no outstanding route selection for that proof")
    key = digest(["choose-clock-route/1", digest(previous), digest(current), old_position, address, eligible])
    return {"scope": [56, 1, *[int(key[i:i + 16], 16) for i in range(0, 64, 16)]],
            "cases": [[pos, list(range(len(eligible)))]]}


def require_route(store, row):
    spec = fields(row["section_route"], ["world", "root", "previous", "position"])
    target = observation_arena.at_root(store, nat(spec["world"]), nat(spec["root"]), KIND)
    previous = observation_arena.at_root(store, store.world, nat(spec["previous"]), KIND)
    observation_arena._current(store, target["owner"])
    claim = route_obligation(previous, target, nat(spec["position"]), row["argument"])
    if claim != row["claim"]:
        raise Refused("route offer differs from its inherited proof and receiving itineraries")


def bind(store, graph, row, cache):
    fields(row, ["query", "clock_section"])
    spec = fields(row["clock_section"], ["world", "root", "component"])
    name, method = row["query"], spec["component"]
    if (not isinstance(name, str) or name not in graph.leaves or not isinstance(method, str)
            or graph.signatures[name] != METHODS.get(method)):
        raise Refused("clock section method has the wrong input or output type")
    pin = nat(spec["world"]), nat(spec["root"])
    def read(arg):
        if pin not in cache:
            item = observation_arena.at_root(store, *pin, KIND)
            observation_arena._current(store, item["owner"])
            classes = {r["representative"]: r for r in item["classes"]}
            roster = [c for c, row in classes.items() if row["selected"]]
            cache[pin] = item, classes, roster, int(digest(item), 16)
        item, classes, roster, stamp = cache[pin]
        citation = (*pin, stamp, tuple(METHODS).index(method))
        if method == "roster":
            return LeafAnswer((True, roster[arg]) if arg < len(roster) else (False, 0), citation)
        pos = arg if method == "status" else arg[0]
        if pos >= len(item["labels"]):
            raise Refused("position lies outside the physical occurrence table")
        c = classes[item["labels"][pos]]
        if method == "status":
            answer = c["status"]
        elif not c["selected"]:
            return None
        elif method == "seek":
            token = arg[1]
            ordinal = next((i for i, (_, _, ref) in enumerate(c["rows"]) if int(ref, 16) == token), None)
            answer = (True, ordinal) if ordinal is not None else (False, 0)
        elif method == "reroute":
            seed, choice = arg[1]
            candidates = [(i, int(row[2], 16)) for i, row in basis_rows(item, c, seed)]
            answer = (True, candidates[choice]) if choice < len(candidates) else (False, (0, 0))
        else:
            n = arg[1][0] if method in ("step", "step-world") else arg[1]
            present = n < len(c["rows"])
            token = c["rows"][n][2] if present else None
            proof = item["proofs"].get(token)
            if method == "evidence":
                answer = present, (bool(c["rows"][n][1]), int(token, 16)) if present else (False, 0)
            elif method == "origin":
                answer = present, (proof["kind"], proof["root"]) if present else (0, 0)
            elif method == "basis":
                answer = (True, basis(proof)) if present else (False, 0)
            elif method == "origin-world":
                answer = (True, proof["world"]) if present else (False, 0)
            else:
                i = arg[1][1]
                if present and i < len(proof["route"]):
                    address = proof.get("hops", [[item["world"], k] for k in proof["route"]])[i]
                    answer = True, address[0 if method == "step-world" else 1]
                else:
                    answer = False, 0
        return LeafAnswer(answer, citation)
    return name, read
