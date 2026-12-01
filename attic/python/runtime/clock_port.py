"""Publish the possible extensions of a historical reading across two presented clocks."""
from cake.word_worker import WordWorker
from calculus.notation import fields, nat, sequence
from . import observation_arena as game
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .environment_witness import insert
from .presented_clock import PresentedClock, comparison, extension
from .vat import Refused


KIND = "presented-clock-port/1"
STATUS = ("Pair", "Bool", "Bool")
PAIR = ("Pair", "Nat", "Nat")
CELL = ("Pair", "Nat", ("Pair", "Nat", "Bool"))
METHODS = {"status": ("Nat", "Nat"), "class": ("Nat", "Nat"), "debt": ("Nat", PAIR), "image": ("Nat", "Nat"),
           "reading": ("Nat", STATUS), "cell": ("Nat", ("Pair", "Bool", CELL)),
           "suffix": (PAIR, ("Pair", "Bool", ("Pair", "Bool", "Nat")))}


def _view(store, spec):
    fields(spec, ["world", "root", "axis", "equations"], ["charts"])
    axis = spec["axis"]
    if axis not in ("middle", "end"):
        raise Refused("a presented clock needs a middle or end occurrence table")
    stencil = game.at_root(store, nat(spec["world"]), nat(spec["root"]))
    table = stencil["occurrences"][axis]
    available = [p[axis] for p in stencil["transports"]]
    chosen = sequence(spec["charts"], "selected clock charts") if "charts" in spec else list(range(len(available)))
    if any(nat(g) >= len(available) for g in chosen):
        raise Refused("the view selects a chart absent from the rooted survey")
    clock = PresentedClock(len(table["pairs"]), [available[g] for g in chosen], spec["equations"])
    return stencil, table, clock


def _report(store, req):
    before, old_table, old = _view(store, req["before"])
    after, _, new = _view(store, req["after"])
    game._current(store, after["owner"])
    certificates = [c.certificate() for c in (old, new)]
    with WordWorker("clockPartitionWorker", "CLOCK_PARTITION_WORKER", [37, 1]) as checker:
        for clock, proof in zip((old, new), certificates):
            if checker.exchange(clock.partition_packet(proof)) != [1]:
                raise Refused("CakeML rejected the clock quotient certificate")
    owner = before["owner"]["ticket"]
    carry = game.read_positions(store.kernel, old_table, owner, req["carry"], "Nat")
    truth = game.read_positions(store.kernel, old_table, owner, req["predicate"], "Bool")
    squares = comparison(old, new, carry, req["generators"])
    edits = extension(old, new, carry, truth)
    if edits["status"] != "extends":
        positions = edits.get("images", edits["positions"])
        view = old if edits["status"] == "old-conflict" else new
        if not view.verify(*positions, edits["proof"]):
            raise Refused("a clock conflict failed independent path replay")
    defect = squares["physical_square"]
    if defect:
        x, y = defect["before_then_carry"], defect["carry_then_after"]
        defect["comparison"] = new.explain(x, y)
        if defect["comparison"] is not None and not new.verify(x, y, defect["comparison"]):
            raise Refused("a clock comparison failed independent path replay")
    return {"owner": after["owner"], "parents": [digest(before), digest(after)], "old_classes": old.classes,
            "new_classes": new.classes, "quotient_certificates": certificates, "images": carry, "predicate_values": truth,
            "comparison": squares, "extension": edits}


def publish(store, req):
    fields(req, ["op", "root", "before", "after", "generators", "carry", "predicate"])
    root = nat(req["root"])
    report = _report(store, req)
    spec = {k: req[k] for k in ("before", "after", "generators", "carry", "predicate")}
    item = {"kind": KIND, "world": store.world, "root": root, "source": spec, **report}
    with store.transaction():
        game._current(store, item["owner"])
        insert(store, item)
    return item


def obligation(item, representative):
    """The address and closed Candle claim for one independent new class."""
    rep = nat(representative)
    ext = item["extension"]
    if ext["status"] != "extends" or rep not in ext["free"]:
        raise Refused("the clock port has no free choice for this class")
    token = digest(item)
    scope = [55, 2, item["world"], item["root"], *[int(token[i:i + 16], 16) for i in range(0, 64, 16)]]
    return [int(token, 16), rep], {"scope": scope, "cases": [[rep, [0, 1]]]}


def require_obligation(store, row):
    pin = fields(row["clock_choice"], ["world", "root"])
    item = game.at_root(store, nat(pin["world"]), nat(pin["root"]), KIND)
    game._current(store, item["owner"])
    _, rep = sequence(row["argument"], "clock choice address", 2)
    address, claim = obligation(item, rep)
    if packed(address) != packed(row["argument"]) or packed(claim) != packed(row["claim"]):
        raise Refused("clock choice names a different port, class or witness claim")


def bind(store, graph, row, cache):
    fields(row, ["query", "clock_port"])
    spec = fields(row["clock_port"], ["world", "root", "component"])
    name, method = row["query"], spec["component"]
    if (not isinstance(name, str) or name not in graph.leaves or not isinstance(method, str)
            or graph.signatures[name] != METHODS.get(method)):
        raise Refused("clock port primitive has an incompatible signature")
    pin = nat(spec["world"]), nat(spec["root"])

    def read(arg):
        if pin not in cache:
            item = game.at_root(store, *pin, KIND)
            game._current(store, item["owner"])
            cache[pin] = item, int(digest(item), 16), dict(item["extension"].get("fixed", []))
        item, proof, fixed = cache[pin]
        old, new = item["images"], item["new_classes"]
        result = item["extension"]
        if method == "status":
            if arg != 0:
                raise Refused("the extension decision takes argument zero")
            answer = ("extends", "old-conflict", "new-conflict").index(result["status"])
        elif method == "image":
            if arg >= len(old):
                raise Refused("old occurrence is outside the clock port")
            answer = old[arg]
        elif method in ("class", "debt", "reading"):
            if arg >= len(new):
                raise Refused("new occurrence is outside the clock port")
            rep = new[arg]
            if method == "class":
                answer = rep
            elif method == "debt":
                answer, _ = obligation(item, rep)
            elif result["status"] != "extends":
                raise Refused("the two historical readings already contradict the clock equations")
            else:
                answer = rep in fixed, fixed.get(rep, False)
        else:
            cells = result.get("proof", ())
            i = arg if method == "cell" else arg[0]
            cell = cells[i] if i < len(cells) else None
            if method == "cell":
                answer = ((True, (cell["relation"], (cell["pivot"], cell["reverse"]))) if cell is not None
                          else (False, (0, (0, False))))
            else:
                word = cell["suffix"] if cell is not None else ()
                j = arg[1]
                answer = (True, (word[j] > 0, abs(word[j]) - 1)) if j < len(word) else (False, (False, 0))
        return LeafAnswer(answer, (*pin, proof, tuple(METHODS).index(method)))
    return name, read
