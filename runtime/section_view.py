"""Receiver-issued, locally named observations of a paid clock section.

The installation is a trusted vat operation. The public root and all query
origins name only the local surface. Its authority, private coordinates,
origin selectors and complete route data are outside the subscriber API.
"""
from calculus.notation import fields, nat, sequence
from . import clock_section, environment_witness, observation_arena
from .capsule_store import packed
from .environment_queries import LeafAnswer
from .language import decimal_text
from .vat import ExpiredCut, Refused


KIND = "section-view/1"
TAG = int.from_bytes(b"LIML.section-view/1", "big")
OPTION = ("Pair", "Bool", "Nat")
METHODS = {"slot": ("Nat", OPTION), "member": ("Nat", "Bool"), "reading": ("Nat", "Nat"),
           "origin": ("Nat", OPTION), "step": (("Pair", "Nat", "Nat"), OPTION)}
SCHEMA = """
CREATE TABLE IF NOT EXISTS section_views (root TEXT PRIMARY KEY, binding TEXT NOT NULL);
"""


def _token(value):
    if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise Refused("expected a full private receipt selector")
    return value


def project(section, roster):
    """Disclose only local names and explicitly admitted facts on the named class."""
    groups = {row["representative"]: row for row in section["classes"]}
    rows, names = [], set()
    for declaration in sequence(roster, "published view roster"):
        fields(declaration, ["name", "point", "reading"], ["origin", "path"])
        name, point = nat(declaration["name"]), nat(declaration["point"])
        if name in names or point >= len(section["labels"]) or type(declaration["reading"]) is not bool:
            raise Refused("invalid section view roster")
        names.add(name)
        group = groups[section["labels"][point]]
        supports = {row[2] for row in group["rows"]} if group["selected"] else set()
        code = group["status"] if group["selected"] and declaration["reading"] else 0
        handle = None
        if "origin" in declaration:
            grant = fields(declaration["origin"], ["token", "as"])
            token, local = _token(grant["token"]), nat(grant["as"])
            if token in supports:
                handle = local
        steps, indices = [], set()
        for grant in sequence(declaration.get("path", []), "path disclosures"):
            fields(grant, ["index", "token", "offset", "as"])
            index, offset, local = nat(grant["index"]), nat(grant["offset"]), nat(grant["as"])
            token = _token(grant["token"])
            if index in indices:
                raise Refused("duplicate public step index")
            indices.add(index)
            if token in supports and offset < len(section["proofs"][token]["route"]):
                steps.append([index, local])
        rows.append([name, code, handle, sorted(steps)])
    return rows


def publish(store, req):
    fields(req, ["op", "root", "section", "roster"])
    root, section_root = nat(req["root"]), nat(req["section"])
    section = observation_arena.at_root(store, store.world, section_root, clock_section.KIND)
    rows = project(section, req["roster"])
    # Keep the private recipe as well as its projection. A root cannot be
    # rebound even when two recipes happen to release the same observations.
    private = {"section": section_root, "owner": section["owner"], "roster": req["roster"], "rows": rows}
    public = {"kind": KIND, "world": store.world, "root": root}
    key = decimal_text(root)
    with store.transaction():
        observation_arena._current(store, private["owner"])
        previous = store.one("SELECT binding FROM section_views WHERE root=?", key)
        if previous is not None and packed(previous) != packed(private):
            raise Refused("the local view name is already bound")
        environment_witness.insert(store, public)
        if previous is None:
            store.db.execute("INSERT INTO section_views VALUES (?,?)", (key, packed(private)))
    return public


def _current(store, world, root):
    try:
        observation_arena.at_root(store, world, root, KIND)
    except Refused:
        raise ExpiredCut("the local section view is unavailable") from None
    binding = store.one("SELECT binding FROM section_views WHERE root=?", decimal_text(root))
    if binding is None:
        raise ExpiredCut("the local section view is unavailable")
    observation_arena._current(store, binding["owner"])
    return binding


def _option(value):
    return (False, 0) if value is None else (True, value)


def bind(store, graph, row, cache):
    fields(row, ["query", "section_view"])
    spec = fields(row["section_view"], ["world", "root", "method"])
    query, method = row["query"], spec["method"]
    if (not isinstance(query, str) or query not in graph.leaves or not isinstance(method, str)
            or graph.signatures[query] != METHODS.get(method)):
        raise Refused("the local view method has an incompatible signature")
    pin = nat(spec["world"]), nat(spec["root"])
    citation = (*pin, TAG, tuple(METHODS).index(method))

    def read(arg):
        if pin not in cache:
            rows = _current(store, *pin)["rows"]
            cache[pin] = ([r[0] for r in rows], {name: (code, handle, dict(steps))
                                                  for name, code, handle, steps in rows})
        names, by_name = cache[pin]
        if method == "slot":
            value = _option(names[arg] if arg < len(names) else None)
        elif method == "member":
            value = arg in by_name
        else:
            name = arg[0] if method == "step" else arg
            code, origin, steps = by_name.get(name, (0, None, {}))
            if method == "reading":
                value = code
            elif method == "origin":
                value = _option(origin)
            else:
                value = _option(steps.get(arg[1]))
        return LeafAnswer(value, citation)

    return query, read


def check_consumed(store, state):
    """Recheck the receiver of each method actually read, inside the writer's transaction."""
    called = {name for name, _ in state["result"]["reads"]}
    pins = {(row["section_view"]["world"], row["section_view"]["root"]) for row in state["cut"]
            if isinstance(row, dict) and "section_view" in row and row["query"] in called}
    for pin in pins:
        _current(store, *pin)
