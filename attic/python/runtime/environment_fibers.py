"""Finite, receiver-admitted alternative derivations for environmental reads.

Case membership is an explicit closed manifest. A proof is admitted by replaying
its finite source derivation at its own receiver-selected cut. For a shared
predicate on statement or proof readings, dynamicFiberSupportTheory's
dfs_diamond_transfer and dfs_residual_minimal classify the new cases which may
need a decision. fiberEvidenceTheory's same_witness_survives instead fixes an
individual case and proof. Both questions have observable answers here.
"""
from types import MappingProxyType

from calculus.notation import nat
from . import json_words
from .capsule_store import digest
from .environment_queries import LeafAnswer
from .vat import Refused


def _manifest(cases):
    manifest = {}
    for label, alternatives in cases.items():
        proofs = tuple(sorted(nat(p) for p in alternatives))
        if len(set(proofs)) != len(proofs):
            raise Refused("duplicate proof in a case")
        manifest[nat(label)] = proofs
    return manifest


class ProofFamily:
    """An immutable finite fiber of actual proofs at each observer case."""

    def __init__(self, environment, cases, offers, *, max_stage):
        nat(max_stage)
        manifest = _manifest(cases)
        required = {proof for proofs in manifest.values() for proof in proofs}
        if required != set(offers) or any(type(p) is not int for p in offers):
            raise Refused("each listed proof needs its own receiving interpretation")
        statements, judgments = {}, {}
        for proof, (certificate, read) in offers.items():
            old = environment.open_certificate(certificate, max_stage=max_stage)
            if old.root_citations[1] != proof:
                raise Refused("offered derivation differs from the manifest proof")
            admitted = old.repair(read)
            statement, checked = admitted.root_citations
            if checked != proof:
                raise Refused("receiving cut does not establish that particular derivation")
            statements[proof] = statement
            # The certificate tables were independently checked. Detect hash
            # aliases across them as well, including at their proper subproofs.
            pending, seen = [proof], set()
            while pending:
                ref = pending.pop()
                if ref in seen:
                    continue
                seen.add(ref)
                body = admitted.resolve(ref)
                encoded = json_words.dumps(body, sort_keys=True)
                if judgments.setdefault(ref, encoded) != encoded:
                    raise Refused("incompatible proof references across admitted offers")
                if body["kind"] == "query-derivation/1":
                    pending.append(body["conclusion"])
                    pending.extend(body["premises"])
        self._install(environment.source_id, manifest, statements, judgments)

    def _install(self, source, manifest, statements, judgments):
        self.source = source
        self.cases = MappingProxyType(manifest)
        self.statements = MappingProxyType(statements)
        self._judgments = MappingProxyType(judgments)
        self.reference = int(digest({"kind": "environment-proof-family/1", "source": source,
                                     "cases": sorted(manifest.items())}), 16)

    def with_cases(self, cases):
        """Classify a subset of these already checked alternatives at an owner-chosen cut."""
        manifest = _manifest(cases)
        roots = {p for proofs in manifest.values() for p in proofs}
        if not roots <= self.statements.keys():
            raise Refused("case names a proof outside the receiving admission")
        judgments, todo = {}, list(roots)
        while todo:
            ref = todo.pop()
            if ref in judgments:
                continue
            judgments[ref] = self._judgments[ref]
            row = self.resolve(ref)
            if row["kind"] == "query-derivation/1":
                todo.append(row["conclusion"])
                todo.extend(row["premises"])
        view = ProofFamily.__new__(ProofFamily)
        view._install(self.source, manifest, {p: self.statements[p] for p in roots}, judgments)
        return view

    def resolve(self, reference):
        if nat(reference) not in self._judgments:
            raise Refused("reference is outside the admitted family")
        return json_words.loads(self._judgments[reference])

    def retain(self, case, proof):
        """Withhold if the selected proof has lost membership, even if its value survives."""
        if nat(proof) in self.cases.get(nat(case), ()):
            return LeafAnswer(proof, (self.reference, case, proof))
        return None


class FiberComparison:
    """The exact obstruction to transferring every pointwise-existential postcondition.

    A postcondition sees one projection of one candidate, uniformly across
    cases. It may distinguish anything in that projection's finite support.
    """
    def __init__(self, old, new, observe):
        if observe not in ("statement", "proof"):
            raise Refused("choose a statement or proof projection")
        for ref in old._judgments.keys() & new._judgments.keys():
            if old._judgments[ref] != new._judgments[ref]:
                raise Refused("reference changes meaning between proof families")
        self.old, self.new, self.observe = old, new, observe
        self.before = self._supports(old)
        self.after = self._supports(new)
        self.uncovered = tuple(sorted(label for label, support in self.after.items()
                                      if not any(prior <= support for prior in self.before.values())))

    def _read(self, family, proof):
        return family.statements[proof] if self.observe == "statement" else proof

    def _supports(self, family):
        return MappingProxyType({label: frozenset(self._read(family, p) for p in proofs)
                                 for label, proofs in family.cases.items()})

    def separator(self, label):
        """A concrete predicate meeting every old support and missing this new one."""
        if nat(label) not in self.uncovered:
            raise Refused("case has no separating predicate")
        return frozenset().union(*self.before.values()) - self.after[label]

    def carry(self, selected):
        """Preserve the projected readings of a particular old choice of proofs.

        Prefer the same case, then old case order. Within the target, prefer the
        exact proof, then the least proof with the selected reading. The recorded
        triple names both actual proofs even when the projection identifies them.
        """
        if (set(selected) != self.old.cases.keys()
                or any(self.old.retain(d, p) is None for d, p in selected.items())):
            raise Refused("expected one live chosen proof for every old case")
        by_reading = {}
        for donor, proof in sorted(selected.items()):
            by_reading.setdefault(self._read(self.old, proof), []).append((donor, proof))
        inherited = {}
        for label, proofs in self.new.cases.items():
            choices = ((donor != label, donor, proof != p, p, proof)
                       for p in proofs
                       for donor, proof in by_reading.get(self._read(self.new, p), ()))
            chosen = min(choices, default=None)
            if chosen is not None:
                _, donor, _, target, previous = chosen
                inherited[label] = donor, previous, target
        return FiberReads(self, selected, inherited)


class FiberReads:
    """Typed read operations consumed directly by native OperationPrograms."""
    signatures = {"family-case": ["Nat", ["Pair", "Bool", "Nat"]],
                  "carried-proof": ["Nat", ["Pair", "Bool", "Nat"]],
                  "retain-proof": [["Pair", "Nat", "Nat"], "Nat"],
                  "proof-reading": ["Nat", "Nat"],
                  "proof-conclusion": ["Nat", "Nat"],
                  "proof-premise": [["Pair", "Nat", "Nat"], ["Pair", "Bool", "Nat"]],
                  "proof-origin": [["Pair", "Nat", "Nat"], ["Pair", "Bool", "Nat"]]}

    def __init__(self, comparison, selected, inherited):
        self.comparison = comparison
        self.inherited = MappingProxyType(inherited)
        self.labels = tuple(sorted(comparison.new.cases))
        self.missing = tuple(d for d in self.labels if d not in inherited)
        self.reference = int(digest({"kind": "environment-proof-selection/1",
                                     "old": comparison.old.reference, "new": comparison.new.reference,
                                     "observe": comparison.observe, "choices": sorted(selected.items())}), 16)

    def __call__(self, name, argument):
        family = self.comparison.new
        if name == "family-case":
            i = nat(argument)
            value = (True, self.labels[i]) if i < len(self.labels) else (False, 0)
            return LeafAnswer(value, (family.reference,))
        if name == "carried-proof":
            if nat(argument) not in family.cases:
                return None
            triple = self.inherited.get(argument)
            if triple is None:
                return LeafAnswer((False, 0), (self.reference,))
            return LeafAnswer((True, triple[2]), (self.reference, *triple))
        if name == "retain-proof":
            return family.retain(*argument)
        if name == "proof-reading":
            if nat(argument) not in family.statements:
                return None
            return LeafAnswer(self.comparison._read(family, argument), (self.reference, argument))
        if name in ("proof-conclusion", "proof-premise", "proof-origin"):
            proof, index = (nat(argument), 0) if name == "proof-conclusion" else map(nat, argument)
            if proof not in family._judgments:
                return None
            body = family.resolve(proof)
            if body["kind"] != "query-derivation/1":
                return None
            if name == "proof-conclusion":
                value = body["conclusion"]
            else:
                words = body["premises" if name == "proof-premise" else "origin"]
                value = (True, words[index]) if index < len(words) else (False, 0)
            return LeafAnswer(value, (family.reference, proof))
        raise Refused("undeclared proof-family read")
