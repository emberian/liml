"""Prove, reopen, or repair a guarded query at a supplied finite observation cut."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from calculus.generative_frame import compute_words, read_words, write_words
from calculus.generative_source import _bool, _ground, _list, _node, _spine, _terms
from calculus.notation import fields, nat, sequence
from runtime.language import decimal_integer


def _index(value, depth):
    if type(value) is bool:
        return f"(S.constant {_bool(value)})"
    tag, n = sequence(value, "observation index", 2)
    if tag != "seen" or nat(n) >= depth:
        raise ValueError("expected an earlier observed value in this scope")
    return "(S.bound " + "(S.there " * n + "S.here" + ")" * n + ")"


def _family(value, depth=0):
    if value == "one":
        return "S.one"
    tree = sequence(value, "guarded family")
    if len(tree) == 3 and tree[0] == "same":
        return f"(S.same {_index(tree[1], depth)} {_index(tree[2], depth)})"
    if len(tree) == 3 and tree[0] == "both":
        return f"(S.both {_family(tree[1], depth)} {_family(tree[2], depth)})"
    if len(tree) == 4 and tree[0] in ("ask", "each"):
        tag, method, subject, body = tree
        key, ticket = sequence(subject, "key and ticket", 2)
        return (f"(S.{tag} {_node('nat', method)} ({_node('term', key)} , {_node('term', ticket)}) "
                f"{_family(body, depth + 1)})")
    raise ValueError("expected one, same, both, ask, or each in the guarded family")


def _fact(row):
    return "(" + " , ".join(_node("nat", x) for x in sequence(row, "fact", 3)) + ")"


def _read(row):
    cut, method, key, ticket, bit = sequence(row, "read permission", 5)
    if nat(bit) > 1:
        raise ValueError("a finite read reports bit 0 or 1")
    return f"({_node('nat', method)} , {_bool(bool(bit))} , {_fact([cut, key, ticket])})"


def _module(data, facts, reads, certificate, replacement):
    fields(data, ("spine", "declarations", "values", "home", "query"))
    spine = sequence(data["spine"], "spine")
    if certificate is None:
        if replacement is not None:
            raise ValueError("a repair needs the original certificate")
        command = "API.prove"
    else:
        old = _terms(certificate, "nat", "certificate")
        command = f"(API.reopen {old})"
        if replacement is not None:
            piece = _terms(replacement, "nat", "replacement")
            command = f"(API.repair {old} {piece})"
    return f"""{{-# OPTIONS --cubical --safe --guardedness #-}}
module IncomingGuardedQuery where
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_,_)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaSyntax as L
import GenerativeGroundSelectors as G
import GenerativeWire as W
import GenerativeGuardedGroundQuery as Ground
import GenerativeGuardedQueryService as API

module S = Ground.S

query : Ground.Query
query = {_family(data['query'])}

words : List ℕ
words = API.At.run {_list(_fact(row) for row in facts)} {_bool(data['home'])} {_list(_read(row) for row in reads)}
  {{Γ = {_spine(spine)}}} {_ground(spine)} {_terms(data['declarations'], 'form', 'declarations')}
  {_terms(data['values'], 'nat', 'values')} query {command}
"""


def _issue(words):
    branches = ("left", "right", "pick-0", "pick-1", "case-0", "case-1")
    reasons = ("wrong-shape", "different", "unavailable-0", "unavailable-1", "missing-case-0", "missing-case-1")
    if not words or any(code < 6 or code > 11 for code in words[:-1]) or words[-1] >= len(reasons):
        raise ValueError("unexpected guarded certificate diagnostic")
    return {"path": [branches[code - 6] for code in words[:-1]], "reason": reasons[words[-1]]}


def check(source, facts, reads, certificate=None, replacement=None, **options):
    """Return a kernel-computed certificate, a semantic refusal, or a particular missing branch."""
    if isinstance(source, Path):
        source = json.loads(source.read_text(encoding="utf-8"), parse_int=decimal_integer)
    with TemporaryDirectory(prefix="liml-guarded-query-") as tmp:
        module = Path(tmp) / "IncomingGuardedQuery.agda"
        module.write_text(_module(source, facts, reads, certificate, replacement), encoding="utf-8")
        words = compute_words(module, "words", **options)
    if words[:1] == [5] and len(words) > 1:
        return {"status": "proved", "certificate": words[1:]}
    if words[:1] == [6]:
        return {"status": "blocked", **_issue(words[1:])}
    if words[:1] == [9] and len(words) > 1:
        return {"status": "repaired", "certificate": words[1:]}
    if len(words) > 2 and words[0] == 10 and 0 < words[1] < len(words) - 2:
        boundary = 2 + words[1]
        return {"status": "partial", "certificate": words[2:boundary], **_issue(words[boundary:])}
    if words[:1] == [11]:
        return {"status": "rejected-replacement", **_issue(words[1:])}
    states = {0: "invalid-scope", 1: "invalid-values", 2: "invalid-subject", 3: "unpaid-source",
              4: "refuted", 7: "malformed-certificate", 8: "reopened", 12: "malformed-replacement"}
    if len(words) != 1 or words[0] not in states:
        raise ValueError("unexpected guarded query response")
    return {"status": states[words[0]]}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    phases = parser.add_subparsers(dest="command", required=True)
    for name in ("prove", "reopen", "repair"):
        phase = phases.add_parser(name)
        phase.add_argument("source", type=Path)
        phase.add_argument("--fact", nargs=3, type=decimal_integer, default=[], action="append",
                           metavar=("PORT", "KEY", "TICKET"))
        phase.add_argument("--read", nargs=5, type=decimal_integer, default=[], action="append",
                           metavar=("PORT", "METHOD", "KEY", "TICKET", "BIT"))
        phase.add_argument("--agda")
        phase.add_argument("--cubical-dir", type=Path)
        if name in ("prove", "repair"):
            phase.add_argument("-o", "--output", type=Path, help="save the checked certificate words")
        if name in ("reopen", "repair"):
            phase.add_argument("certificate", type=Path, help="certificate words from a previous cut")
        if name == "repair":
            phase.add_argument("replacement", type=Path, help="certificate for the outstanding branch body")
    args = parser.parse_args(argv)
    try:
        proof = read_words(args.certificate) if args.command in ("reopen", "repair") else None
        piece = read_words(args.replacement) if args.command == "repair" else None
        result = check(args.source, args.fact, args.read, proof, piece, agda=args.agda, cubical_dir=args.cubical_dir)
        if result["status"] in ("proved", "repaired", "partial") and args.output is not None:
            write_words(result["certificate"], args.output)
        print(json.dumps(result, separators=(",", ":")))
        return 0 if result["status"] in ("proved", "reopened", "repaired") else 1
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
