"""Construct a resident distinguishing two ordered, receiver-admitted proofs."""
from collections import deque
from dataclasses import dataclass
from itertools import zip_longest

from calculus.notation import nat
from .environment_fibers import FiberReads
from .vat import Refused


@dataclass(frozen=True)
class ProofProbe:
    path: tuple
    terminal: str
    index: int | None = None

    def __post_init__(self):
        object.__setattr__(self, "path", tuple(nat(i) for i in self.path))
        if self.terminal == "conclusion":
            if self.index is not None:
                raise ValueError("conclusion takes no index")
        elif self.terminal in ("origin", "edge"):
            nat(self.index)
        else:
            raise ValueError("unknown proof probe")

    def source(self):
        """Return a QueryNetwork with unary entry 'inspect'.

        The first returned bit witnesses reaching the node. The second bit
        witnesses the requested slot. A missing proof withholds the entire
        reply. An edge probe exposes its presence and hides the child word.
        """
        option = ["Pair", "Bool", "Nat"]
        result = ["Pair", "Bool", option]
        proof, slot = {"param": "proof"}, {"param": "slot"}

        def pair(x, y):
            return {"pair": [x, y]}

        def perform(operation, arg, bind, then):
            return {"perform": {"op": operation, "arg": arg, "bind": bind, "then": then}}

        def name(level):
            return f"inspect-{level}" if level else "inspect"

        def decl(level, imports, body):
            return [name(level), {"inputs": {"proof": "Nat"}, "result": result,
                                  "operations": imports, "body": body}]

        method = {"origin": "proof-origin", "edge": "proof-premise",
                  "conclusion": "proof-conclusion"}[self.terminal]
        leaves = {method: FiberReads.signatures[method]}
        if self.path:
            leaves["proof-premise"] = FiberReads.signatures["proof-premise"]

        argument = proof if self.index is None else pair(proof, self.index)
        if self.terminal == "conclusion":
            answer = pair(True, slot)
        elif self.terminal == "edge":
            answer = pair({"fst": slot}, 0)
        else:
            answer = slot
        body = perform(method, argument, "slot", {"return": pair(True, answer)})
        programs = [decl(len(self.path), {method: leaves[method]}, body)]

        # A flat family of separately callable suffixes also admits long paths
        # without recursive host source parsing or copying the remaining tree.
        for level in reversed(range(len(self.path))):
            next_name = name(level + 1)
            next_call = perform(next_name, {"snd": slot}, "observed", {"return": {"param": "observed"}})
            missing_node = {"return": pair(False, pair(False, 0))}
            body = perform("proof-premise", pair(proof, self.path[level]), "slot",
                           {"if": [{"fst": slot}, next_call, missing_node]})
            imports = {"proof-premise": leaves["proof-premise"], next_name: ["Nat", result]}
            programs.append(decl(level, imports, body))
        return {"leaves": leaves, "programs": programs}


def shortest_probe(family, left, right):
    """Find a shortest distinguishing path in one locally checked proof family.

    Proof references are traversal addresses. Only a conclusion reference,
    origin slot, or edge presence can supply a distinguishing observation.
    Shared child pairs are visited once in ordered breadth-first search.
    """
    root = nat(left), nat(right)
    queue, previous = deque([root]), {root: None}

    def finish(current, terminal, index=None):
        path = []
        while previous[current] is not None:
            current, step = previous[current]
            path.append(step)
        return ProofProbe(tuple(reversed(path)), terminal, index)

    while queue:
        current = queue.popleft()
        a, b = map(family.resolve, current)
        if a["kind"] != "query-derivation/1" or b["kind"] != "query-derivation/1":
            raise Refused("expected two held query proofs")
        if a["conclusion"] != b["conclusion"]:
            return finish(current, "conclusion")
        for i, (x, y) in enumerate(zip_longest(a["origin"], b["origin"])):
            if x != y:
                return finish(current, "origin", i)
        xs, ys = a["premises"], b["premises"]
        if len(xs) != len(ys):
            return finish(current, "edge", min(len(xs), len(ys)))
        for i, children in enumerate(zip(xs, ys)):
            if children not in previous:
                previous[children] = current, i
                queue.append(children)
    return None
