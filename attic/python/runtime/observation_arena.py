"""Compile two sealed surveys to a repeated challenge against one committed occurrence."""
from calculus.notation import fields, nat, sequence
from . import chart_game, observation_factor, scoped_store
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .environment_witness import insert
from .language import decimal_text
from .operation_program import OperationProgram
from .vat import ExpiredCut, Refused


KIND = "observation-safety-game/1"
# A commitment includes the identity of the two oriented archived publications.
# Changing the chart or the current authority keeps that identity available.
HANDLE = ("Pair", "Nat", "Nat")
OPTION = ("Pair", "Bool", HANDLE)
GATE = ("Pair", "Bool", "Bool")
STEP = (("Pair", "Nat", HANDLE), OPTION)
METHODS = {"select": ("Nat", OPTION), "survives": (HANDLE, "Bool"),
           "challenge": (("Pair", HANDLE, "Nat"), GATE), "forward": STEP, "backward": STEP}
CHART_INPUTS = dict.fromkeys(("candidate", "position", "reading", "label", "world", "branch",
                              "epoch", "revision", "owner-epoch", "owner-revision"), "Nat")


def read_positions(kernel, table, owner, body, result_type):
    program = OperationProgram.compile(CHART_INPUTS, {}, result_type, body)
    source = table["ticket"]
    context = {k: source[k] for k in ("world", "branch", "epoch", "revision")}
    context.update({"label": table["label"], "owner-epoch": owner["epoch"], "owner-revision": owner["revision"]})
    return [program.run(kernel, dict(context, position=i, candidate=candidate, reading=value)).value
            for i, (candidate, value) in enumerate(table["pairs"])]


def _renaming(kernel, table, owner, expression):
    rows = table["pairs"]
    if isinstance(expression, dict):
        fields(expression, ["resident"])
        p = read_positions(kernel, table, owner, expression["resident"], "Nat")
    else:
        p = [nat(x) for x in sequence(expression, "survey chart permutation")]
    if sorted(p) != list(range(len(rows))):
        raise Refused("a survey chart must permute all physical positions")
    if any(rows[i][1] != rows[j][1] for i, j in enumerate(p)):
        raise Refused("a survey chart changes a published reading")
    return p


def arena(kernel, report, changes):
    middle, end = report["tables"][1:]
    n, m = len(middle["pairs"]), len(end["pairs"])
    done, refused = n + 1, n + 2
    covered = {r["position"]: set(r["ends"]) for r in report["middle"]}
    direct = set(report["direct"])
    ready = [[j in covered, [j + 1]] for j in range(n)]
    states = [[3, True, ready]]
    for j in range(n):
        admitted = covered.get(j, ())
        callbacks = [[k in direct, [j + 1 if k in admitted else refused]] for k in range(m)]
        states.append([2, j in covered, [[True, [done]], *callbacks]])
    states += [[1, True, []], [0, False, []]]
    charts, transports = [], []
    owner = report["owner"]["ticket"]
    for chart in sequence(changes, "survey charts"):
        fields(chart, ["middle", "end"])
        centers = _renaming(kernel, middle, owner, chart["middle"])
        ends = _renaming(kernel, end, owner, chart["end"])
        transports.append({"middle": centers, "end": ends})
        callbacks = [0, *(k + 1 for k in ends)]
        charts.append([[0, 0, centers], *[[j + 1, t + 1, callbacks] for j, t in enumerate(centers)],
                       [done, done, []], [refused, refused, []]])
    return states, charts, transports


class ExpiredSurvey(ExpiredCut):
    """The owner has moved beyond the surveyed cut."""


def _current(store, owner):
    address = decimal_text(nat(owner["branch"]))
    state = store.state(address)
    if state.get("kind") != "scoped" or packed(scoped_store.ticket(store, address, state)) != packed(owner["ticket"]):
        raise ExpiredSurvey("the current survey game owner has changed cut")


def publish(store, req):
    fields(req, ["op", "root", "first", "second", "owner", "origin", "charts"])
    root = nat(req["root"])
    report = observation_factor.compare(store, **{k: req[k] for k in ("first", "second", "owner", "origin")})
    states, charts, transports = arena(store.kernel, report, req["charts"])
    solution = chart_game.solve(store.kernel, states, charts)
    scope = digest(["survey-occurrence/1", [[p["publication"], p["reverse"]] for p in report["publications"]],
                    report["origin"]])
    item = {"kind": KIND, "world": store.world, "root": root, "owner": report["owner"],
            "publications": report["publications"], "start": report["origin"], "scope": scope,
            "charts": req["charts"], "transports": transports, "states": states, "solution": solution,
            "occurrences": dict(zip(("middle", "end"), report["tables"][1:]))}
    with store.transaction():
        _current(store, item["owner"])
        insert(store, item)
    return item


def at_root(store, world, root, kind=KIND):
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if (world != store.world or not isinstance(item, dict) or item.get("kind") != kind
            or item.get("world") != world or item.get("root") != root):
        raise Refused("expected the cited local " + kind + " publication")
    return item


def check_consumed(store, image, kinds):
    """Replay current-owner guards under the same writer lock as the query commit."""
    watched = [(row, tag) for row in image["cut"] if isinstance(row, dict) for tag in kinds.keys() & row.keys()]
    if not watched:
        return
    reached = {(name, packed(arg)) for name, arg in image["result"]["reads"]}
    names = {name for name, _ in reached}
    seen = set()
    for row, tag in watched:
        if row["query"] not in names or ("argument" in row and (row["query"], packed(row["argument"])) not in reached):
            continue
        spec = row[tag]
        pin = spec["world"], spec["root"], kinds[tag]
        if pin not in seen:
            _current(store, at_root(store, *pin)["owner"])
            seen.add(pin)


def bind(store, graph, row, cache):
    fields(row, ["query", "survey_game"])
    spec = fields(row["survey_game"], ["world", "root", "component"])
    name, method = row["query"], spec["component"]
    if (not isinstance(name, str) or name not in graph.leaves or not isinstance(method, str)
            or graph.signatures[name] != METHODS.get(method)):
        raise Refused("survey game method has an incompatible query signature")
    pin = nat(spec["world"]), nat(spec["root"])

    def read(arg):
        if pin not in cache:
            item = at_root(store, *pin)
            _current(store, item["owner"])
            cache[pin] = (item, int(digest(item), 16), set(item["solution"]["winning"]),
                          dict(item["solution"]["policy"]).get(0))
        item, proof, winning, choice = cache[pin]
        scope = int(item["scope"], 16)
        n = len(item["states"][0][2])
        if method == "select":
            if arg != 0:
                raise Refused("survey selection starts at the single ready state")
            value = (choice is not None, (scope, choice if choice is not None else 0))
        else:
            if method in ("forward", "backward"):
                index, handle = arg
            else:
                handle = arg if method == "survives" else arg[0]
            tag, j = handle
            if tag != scope or j >= n:
                raise Refused("historical commitment belongs to another survey occurrence")
            _, admitted, moves = item["states"][1 + j]
            if method == "survives":
                value = j + 1 in winning
            elif method in ("forward", "backward"):
                maps = item["transports"]
                if index < len(maps):
                    perm = maps[index]["middle"]
                    dest = perm[j] if method == "forward" else perm.index(j)
                    value = True, (scope, dest)
                else:
                    value = False, (scope, 0)
            else:
                k = arg[1]
                offered = admitted and k + 1 < len(moves) and moves[k + 1][0]
                value = bool(offered), bool(offered and moves[k + 1][1] == [1 + j])
        return LeafAnswer(value, (*pin, proof, tuple(METHODS).index(method)))
    return name, read
