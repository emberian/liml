"""Check a published correlated-observation DAG against its extensional admission table."""
from cake.word_worker import WordWorker
from calculus.notation import fields, nat
from .vat import Refused


def _sequence(value, label):
    if not isinstance(value, (list, tuple)):
        raise Refused(f"{label} requires a sequence")
    return value


def _sorted_numbers(value, label, *, distinct):
    words = [nat(word) for word in _sequence(value, label)]
    if any(a > b or (distinct and a == b) for a, b in zip(words, words[1:])):
        raise Refused(f"{label} must be sorted" + (" and distinct" if distinct else ""))
    return words


def _list(words):
    return [len(words), *words]


def _rows(table):
    encoded = [len(table)]
    for row in table:
        encoded.extend(_list(row))
    return encoded


def _nodes(atoms, nodes):
    positions = {atom: i for i, atom in enumerate(atoms)}
    words = [len(nodes)]
    for node in nodes:
        if isinstance(node, dict) and "ranks" in node:
            fields(node, ["ranks"])
            ranks = _sorted_numbers(node["ranks"], "terminal ranks", distinct=True)
            words.extend([0, *_list(ranks)])
        else:
            fields(node, ["ask", "no", "yes"])
            atom = nat(node["ask"])
            if atom not in positions:
                raise Refused("decision node asks a fact outside the public menu")
            words.extend([1, positions[atom], nat(node["no"]), nat(node["yes"])])
    return words


def _input(atoms, ranked, plan):
    fields(plan, ["nodes", "root", "depth"], ["uniform", "possible", "worldwise", "inhabited"])
    keys = _sorted_numbers(atoms, "public atoms", distinct=True)
    table = _sequence(ranked, "ranked worlds")
    # Checking the length's logarithm avoids allocating 2**n for a bad table.
    count = len(table)
    if not count or count & (count - 1) or count.bit_length() - 1 != len(keys):
        raise Refused("one row (or None for an excluded world) is required per Boolean assignment")
    rows, present = [], []
    uniform, possible, worldwise = None, set(), True
    for index, row in enumerate(table):
        if row is None:
            rows.append([])
            continue
        # synthesize accepts duplicate ranks; rank membership is a set.
        members = set(_sorted_numbers(row, "admission row", distinct=False))
        rows.append(sorted(members))
        present.append(index)
        uniform = members.copy() if uniform is None else uniform.intersection(members)
        possible.update(members)
        worldwise = worldwise and bool(members)
    summary = {"uniform": sorted(uniform or ()), "possible": sorted(possible),
               "worldwise": worldwise, "inhabited": bool(present)}
    for key, actual in summary.items():
        if key in plan:
            claimed = plan[key]
            if isinstance(actual, list):
                claimed = _sorted_numbers(claimed, f"plan {key}", distinct=True)
            elif type(claimed) is not bool:
                raise Refused(f"plan {key} must be Boolean")
            if claimed != actual:
                raise Refused(f"plan {key} disagrees with the admission table")
    node_list = _sequence(plan["nodes"], "decision nodes")
    network = [*_nodes(keys, node_list), nat(plan["root"]), nat(plan["depth"])]
    domain = [len(keys), *_rows(rows)]
    partial = len(present) != count
    if partial:
        domain.extend(_list(present))
    return keys, present, partial, domain, network, summary


def _success(response, reason):
    if response == [0]:
        raise Refused(f"CakeML rejected {reason}")
    if not response or response[0] != 1:
        raise RuntimeError(f"malformed observation-plan worker response for {reason}")


def verify(atoms, ranked, plan, *, lower=None, world=None):
    """Return [mask, terminal, reads] at every present valuation, in mask order.

    `None` excludes that valuation. An empty row admits an explicit refusal.
    A supplied lower certificate must independently exclude every strategy of
    smaller depth. Without one the depth describes this particular plan.
    `world` requests the exact reached sequence of external atom names and bits.
    """
    keys, present, partial, domain, network, summary = _input(atoms, ranked, plan)
    with WordWorker("observationPlanWorker", "OBSERVATION_PLAN_WORKER", [42, 1]) as checker:
        reported = checker.exchange([4 if partial else 1, *domain, *network])
        _success(reported, "the decision DAG or its stated depth")
        if len(reported) != 2 + 2 * len(present) or reported[1] != len(present):
            raise RuntimeError("incomplete valuation report from observation-plan worker")
        runs = [[mask, leaf, reads] for mask, leaf, reads in zip(present, reported[2::2], reported[3::2])]
        result = {**summary, "depth": plan["depth"], "runs": runs, "optimal": False}
        if lower is not None:
            certificate = [[nat(w) for w in _sequence(row, "lower bound node")]
                           for row in _sequence(lower, "lower bound certificate")]
            answer = checker.exchange([5 if partial else 2, *domain, plan["depth"], *_rows(certificate)])
            _success(answer, "the lower-bound certificate for this admission table")
            if answer != [1]:
                raise RuntimeError("invalid lower-bound acknowledgment")
            result["optimal"] = True
        if world is not None:
            witness = checker.exchange([6 if partial else 3, *domain, *network, nat(world)])
            _success(witness, "the requested valuation or its trace")
            if len(witness) < 3 or len(witness) != 3 + 2 * witness[2]:
                raise RuntimeError("incomplete path from observation-plan worker")
            path = []
            for column, bit in zip(witness[3::2], witness[4::2]):
                if column >= len(keys) or bit > 1:
                    raise RuntimeError("invalid inspection in native decision trace")
                path.append([keys[column], bool(bit)])
            result["trace"] = {"world": world, "leaf": witness[1], "reads": path}
    return result
