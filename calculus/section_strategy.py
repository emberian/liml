"""Elaborate a finite observation strategy to a portable, shared query network."""
from calculus.authored_resident import _pair as pair, _perform as call, _var as var
from calculus.section_reopen import declaration, fst, snd
from runtime.clock_section import METHODS, PAIR
from runtime.vat import Refused


RESOLVED = ("Pair", "Bool", PAIR)
LEAVES = {
    "inspect": (PAIR, "Nat"),
    "choose": (PAIR, "Nat"),
    "resolve": (("Pair", "Nat", PAIR), RESOLVED),
    "step": METHODS["step"],
}


def _natural(value):
    return type(value) is int and value >= 0


def _reachable(nodes, root):
    if not isinstance(nodes, list) or not _natural(root) or root >= len(nodes):
        raise Refused("strategy root must index its node table")
    live, todo = set(), [root]
    while todo:
        i = todo.pop()
        if i in live:
            continue
        live.add(i)
        node = nodes[i]
        if isinstance(node, dict) and node.keys() == {"ranks"}:
            if not isinstance(node["ranks"], list) or not all(map(_natural, node["ranks"])):
                raise Refused("strategy terminal ranks must be natural numbers")
        elif isinstance(node, dict) and node.keys() == {"ask", "no", "yes"}:
            if not _natural(node["ask"]):
                raise Refused("strategy observation needs a natural atom")
            children = node["no"], node["yes"]
            if not all(_natural(child) and child < i for child in children):
                raise Refused("strategy children must precede their parent")
            todo.extend(children)
        else:
            raise Refused("expected a strategy observation or terminal")
    return sorted(live)


def _return_call(method, argument):
    return call(method, argument, "reply", {"return": var("reply")})


def source(nodes, root):
    """Build select(stamp) and dispatch((stamp, position)) from postorder JSON nodes.

    Node indices are stable leaf IDs. The receiver's stamped resolve method
    validates the chosen rank against that leaf and returns (ok,(ordinal,token)).
    Empty terminals call resolve at rank zero to acquire a current refusal.
    A withheld inspection suspends the query. A numeric reply other than 0 or
    1 declines selection. Dispatch returns the first route step at the supplied
    physical position; the caller binds that position and stamp at the same cut.
    """
    programs = []
    stamp = var("stamp")
    selected = ("Nat", RESOLVED)
    declined = {"return": pair(False, pair(0, 0))}

    def name(index):
        return "select" if index == root else f"strategy-{index}"

    for index in _reachable(nodes, root):
        node = nodes[index]
        if "ask" in node:
            no, yes = name(node["no"]), name(node["yes"])
            bit = var("bit")
            test = {"if": [{"eq": [bit, 0]}, _return_call(no, stamp),
                           {"if": [{"eq": [bit, 1]}, _return_call(yes, stamp), declined]}]}
            body = call("inspect", pair(stamp, node["ask"]), "bit", test)
            imports = {"inspect": LEAVES["inspect"], no: selected, yes: selected}
        else:
            common = bool(node["ranks"])
            rank = var("rank") if common else 0
            body = _return_call("resolve", pair(stamp, pair(index, rank)))
            imports = {"resolve": LEAVES["resolve"]}
            if common:
                body = call("choose", pair(stamp, index), "rank", body)
                imports["choose"] = LEAVES["choose"]
        programs.append(declaration(name(index), "stamp", "Nat", imports, RESOLVED, body))

    request, picked = var("request"), var("picked")
    ordinal = fst(snd(picked))
    first_hop = _return_call("step", pair(snd(request), pair(ordinal, 0)))
    dispatch = call("select", fst(request), "picked",
                    {"if": [fst(picked), first_hop, {"return": pair(False, 0)}]})
    programs.append(declaration("dispatch", "request", PAIR, {"select": selected, "step": LEAVES["step"]},
                                METHODS["step"][1], dispatch))
    return {"leaves": {k: list(sig) for k, sig in LEAVES.items()}, "programs": programs}
