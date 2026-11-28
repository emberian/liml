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


def _source(data):
    fields(data, ["spine", "declarations", "frame", "values", "home", "clock"])
    ctx, ground = "L.∅", "G.emptyG"
    for sort in sequence(data["spine"], "spine"):
        if sort == "key":
            ground = f"(G.keyG {ground})"
        elif sort == "ticket":
            ground = f"(G.ticketG {ground})"
        else:
            raise ValueError("this native target needs a spine of key and ticket slots")
        ctx = f"({ctx} L.▻ {_ARITIES[sort]})"
    declarations = _list(_node("form", f) for f in sequence(data["declarations"], "declarations"))
    values = _list(decimal_text(nat(v)) for v in sequence(data["values"], "values"))
    home = _bool(data["home"])
    clock = _list(_bool(b) for b in sequence(data["clock"], "clock"))
    order = ("key", "permit", "destination", "callback")
    frame = fields(data["frame"], order)
    packet = "(R.frame " + " ".join(_node("term", frame[k]) for k in order) + ")"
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
import GenerativeNativeImage as N

incoming : I.Image
incoming = I.image {ctx} {declarations} {packet}

words : List ℕ
words = N.open-words incoming {ground} {values} {home} {clock}
"""


def compile_frame(source, *, agda=None, cubical_dir=None, include_dirs=()):
    """Decode and normalize an untyped JSON frame, or raise ValueError on rejection."""
    from calculus.generative_frame import compute_words

    data = json.loads(source.read_text(encoding="utf-8"), parse_int=decimal_integer) if isinstance(source, Path) else source
    generated = _source(data)
    with TemporaryDirectory(prefix="liml-generative-") as directory:
        module = Path(directory) / "IncomingFrame.agda"
        module.write_text(generated, encoding="utf-8")
        words = compute_words(module, "words", agda=agda, cubical_dir=cubical_dir,
                              include_dirs=include_dirs)
    if not words:
        raise ValueError("Agda rejected the frame, its declarations, or its supplied values")
    return words
