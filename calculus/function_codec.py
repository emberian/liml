"""Canonical natural-word encoding for first-class conversion functions and their frame pools."""
from itertools import repeat

from calculus.notation import fields, nat, sequence


# Each constructor is its tag followed by a batch of length-prefixed fields.
# Types and packages have named JSON forms. All other nodes are [tag, *fields].
_LAYOUT = {
    "package": (("pool", "value"),),
    "type": ((), (), ("type", "type")),
    "ref": (("nat",), ("nat",)),
    "tree": ((), ("ref", "words", "tree"), ("ref", "nat", "nat", "tree", "tree")),
    "term": (("nat",), ("type", "term"), ("term", "term"), ("tree",), ("ref",),
             ("term", "words"), ("term", "term"), ("term", "nat", "nat", "term", "term")),
    "value": (("tree",), ("ref",), ("type", "term", "env")),
}
_ELEMENT = {"pool": "words", "env": "value"}


def _layout(kind, tag):
    if nat(tag) >= len(_LAYOUT[kind]):
        raise ValueError(f"unknown {kind} constructor")
    return _LAYOUT[kind][tag]


def _parts(kind, value):
    if kind == "package":
        fields(value, ["pool", "value"])
        return 0, [value["pool"], value["value"]]
    if kind == "type":
        if value == "Script":
            return 0, []
        if value == "Addr":
            return 1, []
        return 2, sequence(fields(value, ["arrow"])["arrow"], "arrow", 2)
    sequence(value, kind)
    if not value:
        raise ValueError(f"empty {kind} constructor")
    return value[0], value[1:]


def _write(kind, value, out):
    if kind == "nat":
        out.append(nat(value))
        return
    if kind == "words":
        out.extend(nat(n) for n in sequence(value, "words"))
        return
    element = _ELEMENT.get(kind)
    if element:
        children = sequence(value, kind)
        layout = repeat(element)
    else:
        tag, children = _parts(kind, value)
        layout = _layout(kind, tag)
        if len(children) != len(layout):
            raise ValueError(f"wrong number of {kind} fields")
        out.append(tag)
    out.append(len(children))
    for child_kind, child in zip(layout, children):
        # Reserve the length so that nested blocks are emitted in one pass.
        offset = len(out)
        out.append(0)
        _write(child_kind, child, out)
        out[offset] = len(out) - offset - 1


def package_words(package):
    """Serialize the frame pool, value, closure bodies and lexical environments."""
    out = []
    _write("package", package, out)
    return out


def _node(kind, tag, children):
    if kind == "package":
        return dict(pool=children[0], value=children[1])
    if kind == "type":
        if tag == 2:
            return {"arrow": children}
        return ("Script", "Addr")[tag]
    return [tag, *children]


def _read(kind, words, start, end):
    if kind == "words":
        return words[start:end]
    if kind == "nat":
        if end != start + 1:
            raise ValueError("expected a singleton natural field")
        return words[start]
    element = _ELEMENT.get(kind)
    if element:
        layout = repeat(element)
    else:
        if start == end:
            raise ValueError(f"missing {kind} constructor")
        tag = words[start]
        layout = _layout(kind, tag)
        start += 1
    if start == end:
        raise ValueError(f"missing {kind} field count")
    count = words[start]
    pos = start + 1
    if element is None and count != len(layout):
        raise ValueError(f"wrong number of {kind} fields")
    if count > end - pos:
        raise ValueError(f"truncated {kind} fields")
    children = []
    for _, child_kind in zip(range(count), layout):
        if pos == end:
            raise ValueError(f"missing {kind} block length")
        length = words[pos]
        pos += 1
        if length > end - pos:
            raise ValueError(f"truncated {kind} block")
        children.append(_read(child_kind, words, pos, pos + length))
        pos += length
    if pos != end:
        raise ValueError(f"trailing {kind} words")
    if element:
        return children
    return _node(kind, tag, children)


def read_package(words):
    """Decode a whole canonical package, retaining every action word and frame."""
    sequence(words, "function package words")
    for word in words:
        nat(word)
    return _read("package", words, 0, len(words))
