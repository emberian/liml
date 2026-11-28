"""Render first-order frame data as closed constructors for the Cubical Agda decoder."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from calculus.notation import fields, nat, sequence
from runtime.language import decimal_integer, decimal_text


# Tags and operands are data. Only these fixed constructor names enter Agda.
# The decoder checks scope, inferred arities and dependent licenses, including
# the argument of a redex even when the normal form discards it.
_ARITIES = {"key": "L.key", "ticket": "L.ticket"}
_FORMS = {"name": "W.nameW"}
_CONSTRUCTORS = {
    "arity": {
        "arrow": ("L._⇒_", "arity", "arity"),
        "product": ("L._⊗_", "arity", "arity"),
    },
    "form": {
        "reply": ("W.replyW", "term"),
        "pi": ("W.piW", "form", "form"),
        "sigma": ("W.sigmaW", "form", "form"),
    },
    "term": {
        "slot": ("W.slotW", "nat"),
        "lam": ("W.lamW", "form", "term"),
        "app": ("W.appW", "arity", "term", "term"),
        "pair": ("W.pairW", "form", "term", "term"),
        "first": ("W.firstW", "arity", "term"),
        "second": ("W.secondW", "arity", "term"),
        "as": ("W.asW", "term", "form"),
    },
}


def _node(kind, value):
    if kind == "nat":
        return decimal_text(nat(value))
    if isinstance(value, str):
        atoms = _ARITIES if kind == "arity" else _FORMS if kind == "form" else {}
        if value in atoms:
            return atoms[value]
    tree = sequence(value, kind)
    if not tree or not isinstance(tree[0], str) or tree[0] not in _CONSTRUCTORS[kind]:
        raise ValueError(f"unknown {kind} constructor")
    name, *children = _CONSTRUCTORS[kind][tree[0]]
    if len(tree) != len(children) + 1:
        raise ValueError(f"{tree[0]} expects {len(children)} arguments")
    return "(" + " ".join([name, *(_node(k, v) for k, v in zip(children, tree[1:]))]) + ")"


def _list(items):
    return "(" + " ∷ ".join([*items, "[]"]) + ")"


def _bool(value):
    if type(value) is not bool:
        raise ValueError("clock entries and home must be booleans")
    return "true" if value else "false"


def _spine(sorts):
    context = "L.∅"
    for sort in sorts:
        context = f"({context} L.▻ {_node('arity', sort)})"
    return context


def _ground(sorts):
    proof = "G.emptyG"
    for sort in sorts:
        if sort == "key":
            proof = f"(G.keyG {proof})"
        elif sort == "ticket":
            proof = f"(G.ticketG {proof})"
        else:
            raise ValueError("the native receiving spine must consist of key and ticket slots")
    return proof


def _terms(items, kind, label):
    return _list(_node(kind, item) for item in sequence(items, label))


def _receiving(origin, capture):
    if capture is None:
        return _ground(origin), ""
    target = sequence(capture["spine"], "receiving spine")
    formed = _terms(capture["declarations"], "form", "receiving declarations")
    arguments = _terms(capture["arguments"], "term", "capture arguments")
    ground = _ground(target)
    closure = f" {formed} {arguments}"
    return ground, closure


def _stop(checkpoint):
    fields(checkpoint, ["occurrence", "intermediate"])
    address = _terms(checkpoint["occurrence"], "nat", "occurrence")
    saved = _terms(checkpoint["intermediate"], "nat", "intermediate term words")
    return f"(C.stop {address} {saved})"


def _stops(checkpoints):
    return _list(_stop(stop) for stop in sequence(checkpoints, "key trace"))


def _source(data, *, checkpoints=None, occurrence=None, extension=(), regraft=None,
            projection_facts=None, merge_branches=None):
    fields(data, ["spine", "declarations", "frame", "values", "home", "clock"], ["capture"])
    origin = sequence(data["spine"], "spine")
    context = _spine(origin)
    declarations = _terms(data["declarations"], "form", "declarations")
    values = _terms(data["values"], "nat", "values")
    home = _bool(data["home"])
    route = sequence(data["clock"], "clock")
    original_clock = _list(_bool(b) for b in route)
    clock = _list(_bool(b) for b in [*route, *extension])
    order = ("key", "permit", "destination", "callback")
    frame = fields(data["frame"], order)
    packet = "(R.frame " + " ".join(_node("term", frame[k]) for k in order) + ")"

    capture = data.get("capture")
    if "capture" in data:
        fields(capture, ["spine", "declarations", "arguments"])
    ground, closure = _receiving(origin, capture)
    original = f"N.open-words incoming {ground}{closure} {values} {home} {original_clock}"
    baseline = "GenerativeNativeClosureImage" if capture is not None else "GenerativeNativeImage"
    cursor_import = ""
    guarded = ""
    if projection_facts is not None:
        if checkpoints is not None:
            raise ValueError("source projection must be compiled at its initial cut")
        triples = ("(" + " , ".join(_node("nat", n) for n in sequence(fact, "fact", 3)) + ")"
                   for fact in projection_facts)
        projected = "GenerativeNativeSliceCapture" if capture is not None else "GenerativeNativeSliceImage"
        cursor_import = f"open import Cubical.Data.Sigma.Base using (_,_)\nimport {projected} as Projection"
        evaluate = f"Projection.Table.open-words {_list(triples)} {home} incoming {ground}{closure} {values} {original_clock}"
    elif checkpoints is None:
        evaluate = original
    else:
        if regraft is not None:
            fields(regraft, ["spine", "declarations", "arguments", "values"])
            values = _terms(regraft["values"], "nat", "regraft.values")
            ground, closure = _receiving(origin, regraft)
        trace = _stops(checkpoints)
        cursor_import = "import GenerativeKeyTrace as C"
        if merge_branches is not None:
            left, right = merge_branches
            cursor_import += "\nimport GenerativeKeyTraceGrid as Merge"
            program = f"Merge.merge-words incoming {trace} {_stops(left)} {_stops(right)}"
        elif occurrence is not None:
            address = _terms(occurrence, "nat", "occurrence")
            program = f"C.achieve-words incoming {trace} {address}"
        else:
            decoder = "C"
            if closure:
                cursor_import += "\nimport GenerativeNativeClosureTrace as Captured"
                decoder = "Captured"
            program = f"{decoder}.resume-words incoming {ground}{closure} {trace} {values} {home} {clock}"
        # Match the actual opening at the old cut before using a replacement
        # environment. An ill-typed historical capture cannot be repaired by
        # silently skipping it and supplying a well-formed new capture.
        guarded = "on-open : List ℕ → List ℕ → List ℕ\non-open [] _ = []\non-open (_ ∷ _) result = result\n"
        evaluate = f"on-open ({original}) ({program})"

    return f"""{{-# OPTIONS --cubical --safe --guardedness #-}}
module IncomingFrame where
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaSyntax as L
import GenerativeWire as W
import GenerativeWirePacket as R
import GenerativeWireImage as I
import GenerativeGroundSelectors as G
import {baseline} as N
{cursor_import}

incoming : I.Image
incoming = I.image {context} {declarations} {packet}

{guarded}
words : List ℕ
words = {evaluate}
"""


def _evaluate(source, failure, options, **cursor):
    from calculus.generative_frame import compute_words

    if isinstance(source, Path):
        source = json.loads(source.read_text(encoding="utf-8"), parse_int=decimal_integer)
    generated = _source(source, **cursor)
    with TemporaryDirectory(prefix="liml-generative-") as directory:
        module = Path(directory) / "IncomingFrame.agda"
        module.write_text(generated, encoding="utf-8")
        words = compute_words(module, "words", **options)
    if not words:
        raise ValueError(failure)
    return words


def compile_frame(source, *, projection_facts=None, **options):
    """Decode and normalize an untyped JSON frame, or raise ValueError on rejection."""
    if projection_facts is not None:
        return _evaluate(source, "Agda rejected the original source or its full cut before projection", options,
                         projection_facts=projection_facts)
    return _evaluate(source, "Agda rejected the frame, its declarations, capture, or supplied values", options)


def advance_frame(source, checkpoints, occurrence, **options):
    """Validate every saved step and compute the next addressed contraction."""
    return _evaluate(source, "Agda rejected the source, key trace, or selected contraction", options,
                     checkpoints=sequence(checkpoints, "key trace"),
                     occurrence=sequence(occurrence, "occurrence"))


def merge_branches(source, common, left, right, **options):
    """Replay both suffixes and return the checked intermediates added in each order."""
    words = _evaluate(source, "Agda rejected the common trace, recorded intermediates, or independence of the branches",
                      options, checkpoints=common, merge_branches=(left, right))
    if words[0] != 1:
        raise ValueError("unexpected response from the key trace merge")
    offset = 1

    def unpack(branch):
        nonlocal offset
        stops = []
        for step in branch:
            if offset >= len(words):
                raise ValueError("missing merged checkpoint")
            length = words[offset]
            offset += 1
            end = offset + length
            if length == 0 or end > len(words):
                raise ValueError("invalid merged checkpoint length")
            stops.append({"occurrence": step["occurrence"], "intermediate": words[offset:end]})
            offset = end
        return stops

    after_left, after_right = unpack(right), unpack(left)
    if offset != len(words):
        raise ValueError("unexpected trailing merged checkpoints")
    return after_left, after_right


def resume_trace_frame(source, checkpoints, *, extension=(), regraft=None, **options):
    """Replay the full annotated trace before opening the suspended request."""
    return _evaluate(source, "Agda rejected the saved key trace or its receiving environment", options,
                     checkpoints=sequence(checkpoints, "key trace"), extension=extension, regraft=regraft)


def park_frame(source, occurrence, **options):
    """Check the original program and serialize its key after one addressed contraction."""
    return advance_frame(source, [], occurrence, **options)


def resume_frame(source, occurrence, residual_words, *, extension=(), regraft=None, **options):
    """Resume the original one-stop wire format through the same full-trace check."""
    stop = {"occurrence": occurrence, "intermediate": residual_words}
    return resume_trace_frame(source, [stop], extension=extension, regraft=regraft, **options)
