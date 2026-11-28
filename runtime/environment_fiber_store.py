"""Durable comparison of sealed local query derivations under receiver-selected cuts.

Offer cuts accept local immutable table and Candle publications. The consumer
selects an immutable comparison by root on every start/renew. Selecting a new
root or withdrawing the binding can revoke live membership. Earlier seals and
their original proof identities remain available as historical records.
"""
from calculus.notation import fields, nat, sequence
from .capsule_store import digest, packed
from .environment_fibers import FiberComparison, FiberReads, ProofFamily
from .environment_queries import LeafAnswer
from .environment_witness import insert
from .language import decimal_text
from .operation_program import value_type
from .recursive_environment import RecursiveEnvironment
from .vat import Refused


KIND = "environment-proof-family"


def _local(store, root, kind):
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))
    if (not isinstance(item, dict) or item.get("kind") != kind
            or item.get("world") != store.world or item.get("root") != root):
        raise Refused("expected an immutable local " + kind + " root")
    return item


def _indexed(rows, what):
    result = {}
    for row in sequence(rows, what):
        label, value = sequence(row, what + " entry", 2)
        if nat(label) in result:
            raise Refused("duplicate index in " + what)
        result[label] = value
    return result


def _sealed(store, root, limit):
    seal = _local(store, root, "environment-query")
    archive = seal["archive"]
    if not isinstance(archive, dict) or archive.get("format") != "recursive-environment/1":
        raise Refused("family admission requires a sealed recursive query")
    if nat(archive["stage"]) > nat(limit):
        raise Refused("sealed query exceeds the admitted stage")
    return seal


def _selection(store, old, spec):
    if isinstance(spec, dict) and "chosen" in spec:
        fields(spec, ["chosen"])
        return _indexed(spec["chosen"], "owner choices"), "owner"
    fields(spec, ["seal", "query", "cut", "max_stage"])
    seal = _sealed(store, spec["seal"], spec["max_stage"])
    alias = spec["query"]
    cut = sequence(spec["cut"], "historical consumer cut")
    if digest(cut) != seal["ticket"]["cut"]:
        raise Refused("selection does not name the cut of the sealed consumer")
    bindings = [r["family"] for r in cut if isinstance(r, dict) and r.get("query") == alias and "family" in r]
    if len(bindings) != 1 or bindings[0]["method"] != "retain-proof":
        raise Refused("selection does not identify a historical retain-proof method")
    prior = nat(bindings[0]["publication"])
    _local(store, prior, KIND)
    consumer = RecursiveEnvironment(store.kernel, seal["source"])
    saved = consumer.open(seal["archive"])
    chosen = {}
    # This local seal and its committed cut establish historical choices only.
    # Their present eligibility is checked again against the receiving offer bank.
    for name, arg, proof, origin in saved.primitive_evidence():
        if name == alias:
            case, picked = arg
            if (picked != proof or origin != (store.world, prior, old.reference, case, proof)
                    or chosen.setdefault(case, proof) != proof):
                raise Refused("consumer selected conflicting proofs or a different prior fiber")
    return chosen, "sealed"


def _acquire(store, spec, cut_reader):
    environment = RecursiveEnvironment(store.kernel, spec["source"])
    stage = nat(spec["max_stage"])
    before, after = (_indexed(spec[k], k + " cases") for k in ("before", "after"))
    required = {nat(p) for cases in (before, after) for ps in cases.values()
                for p in sequence(ps, "case alternatives")}
    offers = {}
    for row in sequence(spec["offers"], "receiving offer pins"):
        fields(row, ["proof", "seal", "cut"])
        proof = nat(row["proof"])
        if proof in offers or proof not in required:
            raise Refused("unexpected or repeated receiving proof offer")
        seal = _sealed(store, row["seal"], stage)
        image = environment.open(seal["archive"])
        if image.root_citations[1] != proof:
            raise Refused("local query seal does not establish the named proof")
        # These are owner-selected interpretations. A nested whole-method fiber
        # or an open network question would need a different dependency semantics.
        pins = sequence(row["cut"], "independent receiving proof cut")
        for pin in pins:
            if isinstance(pin, dict):
                fields(pin, ["query", "argument", "root", "claim"])
            else:
                sequence(pin, "local table pin", 4)
        read, _ = cut_reader(store, environment, pins, None)
        offers[proof] = image.certificate(), read
    if offers.keys() != required:
        raise Refused("a family case lacks its receiving proof offer")
    bank = ProofFamily(environment, {0: required}, offers, max_stage=stage)
    old, new = bank.with_cases(before), bank.with_cases(after)
    comparison = FiberComparison(old, new, spec["observe"])
    selected, origin = _selection(store, old, spec["selection"])
    return comparison.carry(selected), origin


def publish(store, req, cut_reader):
    fields(req, ["op", "root", "source", "max_stage", "before", "after", "offers", "observe", "selection"])
    root = nat(req["root"])
    spec = {k: v for k, v in req.items() if k not in ("op", "root")}
    family, source = _acquire(store, spec, cut_reader)
    item = {"kind": KIND, "world": store.world, "root": root, "spec": spec}
    with store.transaction():
        insert(store, item)
    return {"world": store.world, "root": root, "selection": source, "reference": family.reference,
            "uncovered": family.comparison.uncovered, "missing": family.missing}


def bind(store, graph, row, cut_reader, cache):
    fields(row, ["query", "family"])
    spec = fields(row["family"], ["publication", "method"])
    name, method, root = row["query"], spec["method"], nat(spec["publication"])
    if (not isinstance(name, str) or name not in graph.leaves
            or not isinstance(method, str) or method not in FiberReads.signatures):
        raise Refused("a proof-family binding requires a typed primitive and a registered method")
    if graph.signatures[name] != tuple(value_type(t) for t in FiberReads.signatures[method]):
        raise Refused("proof-family method has a different query signature")

    def read(argument):
        if root not in cache:
            item = _local(store, root, KIND)
            cache[root], _ = _acquire(store, item["spec"], cut_reader)
        answer = cache[root](method, argument)
        if answer is None:
            return None
        return LeafAnswer(answer.value, (store.world, root, *answer.origin))
    return name, read
