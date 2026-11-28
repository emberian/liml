"""Quote a shared route repair against each continuation at an identified clock class."""
from calculus.notation import fields, nat, sequence
from . import clock_section as section, environment_witness, observation_arena
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .operation_program import OperationCursor, OperationProgram
from .vat import Refused


KIND = "shared-section-repair/1"
PAIR = section.PAIR
HOP = ("Pair", "Bool", PAIR)
RESOLVED = ("Pair", "Bool", PAIR)

METHODS = {"possible": ("Nat", "Bool"), "resolve": (PAIR, RESOLVED)}
FIELDS = {"position": "Nat", "ordinal": "Nat", "reading": "Bool", "token": "Nat", "depth": "Nat",
          "origin-world": "Nat", "origin-root": "Nat", "occurrence": "Nat"}
INPUTS = {side + "-" + field: typ for side in ("old", "new") for field, typ in FIELDS.items()}
OPS = {side + "-hop": ("Nat", HOP) for side in ("old", "new")}


def _observation(item, ordinal, row):
    point, bit, token = row
    proof = item["proofs"][token]
    hops = proof["hops"] if "hops" in proof else [[item["world"], k] for k in proof["route"]]
    return ({"position": point, "ordinal": ordinal, "reading": bool(bit), "token": int(token, 16),
             "depth": len(hops), "origin-world": proof["world"], "origin-root": proof["root"],
             "occurrence": proof["occurrence"]}, hops)


def open_admission(kernel, program, old, new):
    values = {side + "-" + k: v for side, (row, _) in (("old", old), ("new", new)) for k, v in row.items()}
    routes = {"old-hop": old[1], "new-hop": new[1]}
    return program.cursor(kernel, values), routes


def walk_hops(kernel, cursor, routes):
    while isinstance(cursor, OperationCursor) and cursor.call.operation in routes:
        hops, i = routes[cursor.call.operation], cursor.call.argument
        cursor = cursor.resume(kernel, (True, hops[i]) if i < len(hops) else (False, (0, 0)))
    return cursor


def _accept(kernel, program, old, new):
    cursor, routes = open_admission(kernel, program, old, new)
    return walk_hops(kernel, cursor, routes).value


def _section(store, root):
    return observation_arena.at_root(store, store.world, nat(root), section.KIND)


def open_cohort(store, req, operations):
    position = nat(req["position"])
    target = _section(store, req["current"])
    observation_arena._current(store, target["owner"])
    future = section.selected_class(target, position)
    if not future["selected"]:
        raise Refused("select a receiving class visible in this section")
    obligations = sequence(req["obligations"], "saved continuation obligations")
    if not obligations:
        raise Refused("a shared repair requires at least one saved continuation")
    saved, basis, labels = [], None, set()
    for entry in obligations:
        fields(entry, ["case", "section", "position", "ordinal", "accept"])
        case, ordinal = nat(entry["case"]), nat(entry["ordinal"])
        if case in labels:
            raise Refused("duplicate continuation label in a shared repair")
        labels.add(case)
        old = _section(store, entry["section"])
        original = section.selected_class(old, entry["position"])
        if not original["selected"] or ordinal >= len(original["rows"]):
            raise Refused("the archived continuation cites an unavailable occurrence")
        row = original["rows"][ordinal]
        seed = section.basis(old["proofs"][row[2]])
        if basis is not None and basis != seed:
            raise Refused("the saved continuations refer to different original observations")
        basis = seed
        program = OperationProgram.compile(INPUTS, operations, "Bool", entry["accept"])
        saved.append((case, _observation(old, ordinal, row), program))
    return target, basis, saved, section.basis_rows(target, future, basis)


def publish(store, req):
    fields(req, ["op", "root", "current", "position", "obligations"])
    root, position, obligations = nat(req["root"]), nat(req["position"]), req["obligations"]
    target, basis, saved, offers = open_cohort(store, req, OPS)
    observations = [_observation(target, index, row) for index, row in offers]
    cases, common = [], set(range(len(offers)))
    for case, old, policy in saved:
        options = [i for i, new in enumerate(observations) if _accept(store.kernel, policy, old, new)]
        cases.append([case, options])
        common.intersection_update(options)
    rejected = [[i, next(case for case, options in cases if i not in options)]
                for i in range(len(offers)) if i not in common]
    # Bind the rank to its physical row, full receipt, source programs and receiving authority.
    candidates = [[n, row[2]] for n, row in offers]
    key = digest([KIND, store.world, root, digest(target), position, obligations, candidates, cases])
    stamp = int(key, 16)
    claim = environment_witness.claim({"scope": [56, 2, *[int(key[i:i+16], 16) for i in range(0, 64, 16)]],
                                        "cases": cases})
    item = {"kind": KIND, "world": store.world, "root": root, "owner": target["owner"], "current": target["root"],
            "position": position, "basis": basis, "obligations": obligations, "candidates": candidates,
            "address": [stamp, position], "claim": claim, "common": sorted(common), "rejected": rejected}
    with store.transaction():
        observation_arena._current(store, target["owner"])
        environment_witness.insert(store, item)
    return item


def _at(store, source):
    item = observation_arena.at_root(store, nat(source["world"]), nat(source["root"]), KIND)
    observation_arena._current(store, item["owner"])
    return item


def require(store, row):
    spec = fields(row["shared_route"], ["world", "root"])
    item = _at(store, spec)
    if packed(item["address"]) != packed(row["argument"]) or packed(item["claim"]) != packed(row["claim"]):
        raise Refused("the offered route differs from the common receiving obligation")


def bind(store, graph, row, cache):
    fields(row, ["query", "section_repair"])
    spec = fields(row["section_repair"], ["world", "root", "method"])
    name, method = row["query"], spec["method"]
    if (not isinstance(name, str) or not isinstance(method, str) or name not in graph.leaves
            or graph.signatures[name] != METHODS.get(method)):
        raise Refused("the shared repair method has an incompatible signature")
    pin = nat(spec["world"]), nat(spec["root"])
    def read(argument):
        if pin not in cache:
            cache[pin] = _at(store, spec)
        item = cache[pin]
        stamp = item["address"][0]
        if method == "possible":
            if argument != stamp:
                raise Refused("the continuation requested a different shared repair")
            answer = bool(item["common"])
        else:
            expected, rank = argument
            if expected != stamp:
                raise Refused("the selected rank belongs to another route quotation")
            if rank in item["common"]:
                ordinal, token = item["candidates"][rank]
                answer = True, (ordinal, int(token, 16))
            else:
                answer = False, (0, 0)
        return LeafAnswer(answer, (*pin, stamp, tuple(METHODS).index(method)))
    return name, read
