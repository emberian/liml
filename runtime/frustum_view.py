"""Revision-checked derivatives for the camera/mesh/shade frustum in Agda.

The authority sends a complete baseline on request and anchored splices while
subscribed. A culled object occupies a source position but transmits no vertices.
The viewport retains one shaded chunk per source position. Subtree row counts
and visible widths let a splice recover an anchor rank without rendering either
unchanged side. A transport gap requests a fresh baseline.
"""
from dataclasses import dataclass
from hashlib import sha256

from .vat import Refused


# Source evidence and display receipts occupy disjoint tags on the words wire.
_FRAME, _SPLICE = 16, 17


def _nat(value):
    if type(value) is not int or value < 0:
        raise Refused("frustum words must be naturals")
    return value


def _words(values):
    if not isinstance(values, (list, tuple)):
        raise Refused("expected a sequence of frustum words")
    return tuple(_nat(value) for value in values)


def _stamp(domain, words):
    digest = sha256(domain)
    for word in words:
        bits = word.to_bytes(max(1, (word.bit_length() + 7) // 8), "big")
        digest.update(len(bits).to_bytes(8, "big"))
        digest.update(bits)
    return int.from_bytes(digest.digest(), "big")


@dataclass(frozen=True)
class SceneObject:
    visible: bool
    vertices: tuple

    def __post_init__(self):
        if type(self.visible) is not bool:
            raise Refused("scene visibility must be Boolean")
        object.__setattr__(self, "vertices", _words(self.vertices))


def mesh(*vertices):
    return SceneObject(True, vertices)


def outside(*vertices):
    return SceneObject(False, vertices)


def _objects(objects):
    if not isinstance(objects, (list, tuple)) or any(not isinstance(o, SceneObject) for o in objects):
        raise Refused("expected a sequence of scene objects")
    return tuple(objects)


def _encode_rows(objects):
    out = [len(objects)]
    for obj in objects:
        if obj.visible:
            out.extend((1, len(obj.vertices), *obj.vertices))
        else:
            out.append(0)
    return tuple(out)


def _decode_rows(words, offset):
    if offset >= len(words):
        raise Refused("missing frustum row count")
    count, cursor = words[offset], offset + 1
    rows = []
    for _ in range(count):
        if cursor >= len(words):
            raise Refused("incomplete frustum row")
        tag = words[cursor]
        cursor += 1
        if tag == 0:
            rows.append(())
        elif tag == 1 and cursor < len(words):
            size = words[cursor]
            cursor += 1
            if size > len(words) - cursor:
                raise Refused("incomplete mesh vertices")
            rows.append(words[cursor:cursor + size])
            cursor += size
        else:
            raise Refused("invalid frustum object tag")
    if cursor != len(words):
        raise Refused("trailing frustum words")
    return rows


class SceneAuthority:
    """A trusted publisher. Its local archive retains geometry for future edits."""

    def __init__(self, stream, objects):
        self.stream = _nat(stream)
        self.revision = 0
        self._objects = list(_objects(objects))
        self._stamp = _stamp(b"frustum-baseline", (stream, *_encode_rows(self._objects)))

    def baseline(self):
        return (_FRAME, self.stream, self.revision, self._stamp, *_encode_rows(self._objects))

    def splice(self, offset, remove_count, inserted):
        offset, remove_count = _nat(offset), _nat(remove_count)
        if offset > len(self._objects) or remove_count > len(self._objects) - offset:
            raise Refused("splice outside authoritative scene")
        inserted = _objects(inserted)
        edits = (offset, remove_count, *_encode_rows(inserted))
        after = _stamp(b"frustum-splice", (self.stream, self.revision, self._stamp, *edits))
        receipt = (_SPLICE, self.stream, self.revision, self._stamp, after, *edits)
        self._objects[offset:offset + remove_count] = inserted
        self.revision += 1
        self._stamp = after
        return receipt

    def fork(self, stream):
        if _nat(stream) == self.stream:
            raise Refused("an independent scene fork needs a fresh stream")
        return SceneAuthority(stream, self._objects)

    def snapshot(self):
        return {"stream": self.stream, "revision": self.revision, "stamp": self._stamp,
                "objects": [[o.visible, list(o.vertices)] for o in self._objects]}

    @classmethod
    def restore(cls, data):
        try:
            scene = cls(data["stream"], [SceneObject(v, xs) for v, xs in data["objects"]])
            rev, stamp = _nat(data["revision"]), _nat(data["stamp"])
            if not rev and stamp != scene._stamp:
                raise Refused("initial scene stamp disagrees with its contents")
            scene.revision, scene._stamp = rev, stamp
            return scene
        except (TypeError, KeyError, ValueError) as error:
            raise Refused("invalid scene archive") from error


# AVL rope. Leaves correspond to source positions, including culled positions.
@dataclass(frozen=True, slots=True)
class _Leaf:
    rows: tuple
    count = height = 1

    @property
    def width(self):
        return len(self.rows)


@dataclass(frozen=True, slots=True)
class _Branch:
    left: object
    right: object
    count: int
    width: int
    height: int


def _branch(left, right):
    return _Branch(left, right, left.count + right.count, left.width + right.width,
                   max(left.height, right.height) + 1)


def _balance(left, right):
    if left.height > right.height + 1:
        if left.left.height >= left.right.height:
            return _branch(left.left, _branch(left.right, right))
        middle = left.right
        return _branch(_branch(left.left, middle.left), _branch(middle.right, right))
    if right.height > left.height + 1:
        if right.right.height >= right.left.height:
            return _branch(_branch(left, right.left), right.right)
        middle = right.left
        return _branch(_branch(left, middle.left), _branch(middle.right, right.right))
    return _branch(left, right)


def _join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        return _balance(left.left, _join(left.right, right))
    if right.height > left.height + 1:
        return _balance(_join(left, right.left), right.right)
    return _branch(left, right)


def _split(tree, count):
    if not count:
        return None, tree
    if count == tree.count:
        return tree, None
    if count <= tree.left.count:
        left, middle = _split(tree.left, count)
        return left, _join(middle, tree.right)
    middle, right = _split(tree.right, count - tree.left.count)
    return _join(tree.left, middle), right


def _build(chunks):
    def build(start, end):
        if start == end:
            return None
        if start + 1 == end:
            return _Leaf(chunks[start])
        middle = (start + end) // 2
        return _branch(build(start, middle), build(middle, end))

    return build(0, len(chunks))


def _chunks(tree):
    if isinstance(tree, _Leaf):
        yield tree.rows
    elif tree is not None:
        yield from _chunks(tree.left)
        yield from _chunks(tree.right)


def _flatten(tree):
    return tuple(vertex for row in _chunks(tree) for vertex in row)


def _shade(raw):
    return [tuple(v + 1 for v in row) for row in raw]


@dataclass(frozen=True)
class ScreenFrame:
    stream: int
    revision: int
    rows: tuple

    def words(self):
        return (0, self.stream, self.revision, len(self.rows), *self.rows)


@dataclass(frozen=True)
class ScreenSplice:
    stream: int
    revision: int
    offset: int
    erased: tuple
    inserted: tuple

    def words(self):
        return (1, self.stream, self.revision, self.offset, len(self.erased),
                *self.erased, len(self.inserted), *self.inserted)


@dataclass(frozen=True)
class NeedBaseline:
    stream: int
    revision: int

    def words(self):
        return (2, self.stream, self.revision)


@dataclass(frozen=True)
class RejectedInput:
    """The transport delivered an occurrence whose body was invalid."""
    def words(self):
        return (3,)


def decode_patch(packet):
    ws = _words(packet)
    if len(ws) >= 4 and ws[0] == 0 and len(ws) == 4 + ws[3]:
        return ScreenFrame(ws[1], ws[2], ws[4:])
    if len(ws) >= 6 and ws[0] == 1:
        end = 5 + ws[4]
        if end < len(ws) and len(ws) == end + 1 + ws[end]:
            return ScreenSplice(ws[1], ws[2], ws[3], ws[5:end], ws[end + 1:])
    if len(ws) == 3 and ws[0] == 2:
        return NeedBaseline(ws[1], ws[2])
    if ws == (3,):
        return RejectedInput()
    raise Refused("invalid screen receipt")


class RankedViewport:
    """A receiver's rank-bearing residual; all state changes commit after validation."""

    def __init__(self):
        self._root = None
        self.stream = self.revision = self._stamp = None
        self._wanted = None

    @property
    def needs_baseline(self):
        return self.stream is None or self._wanted is not None

    @property
    def screen(self):
        return None if self.stream is None else _flatten(self._root)

    def rank(self, anchor):
        anchor = _nat(anchor)
        if self.stream is None or anchor > (self._root.count if self._root else 0):
            raise Refused("anchor outside committed viewport")
        branch, rank = self._root, 0
        while branch is not None and anchor:
            if anchor == branch.count:
                return rank + branch.width
            if anchor < branch.left.count:
                branch = branch.left
            else:
                anchor -= branch.left.count
                rank += branch.left.width
                branch = branch.right
        return rank

    def _need(self, stream, revision, stamp):
        if self._wanted is not None:
            previous_stream, previous_revision, previous_stamp = self._wanted
            if previous_stream == stream and (revision < previous_revision
                                               or (revision, stamp) == (previous_revision, previous_stamp)):
                return None
        self._wanted = stream, revision, stamp
        return NeedBaseline(stream, revision).words()

    def apply(self, packet):
        ws = _words(packet)
        if len(ws) >= 5 and ws[0] == _FRAME:
            return self._baseline(ws)
        if len(ws) >= 8 and ws[0] == _SPLICE:
            return self._splice(ws)
        raise Refused("invalid frustum packet")

    def _baseline(self, ws):
        _, stream, rev, stamp = ws[:4]
        raw = _decode_rows(ws, 4)
        if rev == 0 and stamp != _stamp(b"frustum-baseline", (stream, *ws[4:])):
            raise Refused("invalid opening frame stamp")
        if self._wanted is not None:
            wanted_stream, minimum, required = self._wanted
            if stream == wanted_stream:
                if rev < minimum or (rev == minimum and stamp != required):
                    return None
            elif stream == self.stream:
                return None
        if stream == self.stream:
            if rev < self.revision:
                return None
            if (rev == self.revision and stamp != self._stamp
                    and self._wanted != (stream, rev, stamp)):
                raise Refused("two baselines claim the same source revision")
        chunks = _shade(raw)
        if stream == self.stream and (rev, stamp) == (self.revision, self._stamp):
            if list(_chunks(self._root)) != chunks:
                raise Refused("one frame revision supplied different rank evidence")
        root = _build(chunks)
        receipt = ScreenFrame(stream, rev, _flatten(root)).words()
        self.stream, self.revision, self._stamp = stream, rev, stamp
        self._root, self._wanted = root, None
        return receipt

    def _splice(self, ws):
        _, stream, base, before, after, offset, remove = ws[:7]
        raw = _decode_rows(ws, 7)
        if after != _stamp(b"frustum-splice", (stream, base, before, *ws[5:])):
            raise Refused("invalid splice stamp")
        if stream == self.stream and base + 1 < self.revision:
            return None
        if stream == self.stream and (base + 1, after) == (self.revision, self._stamp):
            return None
        if self.needs_baseline or (stream, base, before) != (self.stream, self.revision, self._stamp):
            return self._need(stream, base + 1, after)
        count = self._root.count if self._root else 0
        if offset > count or remove > count - offset:
            raise Refused("splice exceeds retained source shape")
        left, tail = _split(self._root, offset)
        old, right = _split(tail, remove)
        insertion = _build(_shade(raw))
        erased, inserted = _flatten(old), _flatten(insertion)
        root = _join(_join(left, insertion), right)
        receipt = None
        if erased != inserted:
            rank = left.width if left else 0
            receipt = ScreenSplice(stream, base + 1, rank, erased, inserted).words()
        self._root, self.revision, self._stamp = root, base + 1, after
        return receipt

    def _checksum(self):
        # Trusted local captures. Detect damage to a row boundary even where
        # concatenating the new chunks gives exactly the old displayed pixels.
        def words():
            if self.stream is None:
                yield 0
            else:
                yield from (1, self.stream, self.revision, self._stamp)
            yield self._root.count if self._root else 0
            for chunk in _chunks(self._root):
                yield len(chunk)
                yield from chunk
            if self._wanted is None:
                yield 0
            else:
                yield from (1, *self._wanted)

        return _stamp(b"frustum-residual", words())

    def snapshot(self):
        return {"version": 1, "stream": self.stream, "revision": self.revision, "stamp": self._stamp,
                "chunks": [list(c) for c in _chunks(self._root)], "checksum": self._checksum(),
                "wanted": list(self._wanted) if self._wanted else None}

    @classmethod
    def restore(cls, data):
        view = cls()
        try:
            if type(data["version"]) is not int or data["version"] != 1:
                raise Refused("unknown ranked viewport image")
            if not isinstance(data["chunks"], (list, tuple)):
                raise Refused("expected a sequence of retained row chunks")
            chunks = [_words(c) for c in data["chunks"]]
            if any(0 in c for c in chunks):
                raise Refused("unshaded vertex in a screen cache")
            stream, rev, stamp = data["stream"], data["revision"], data["stamp"]
            if stream is None:
                if rev is not None or stamp is not None or chunks:
                    raise Refused("unexpected ranks for an unopened viewport")
            else:
                view.stream, view.revision, view._stamp = map(_nat, (stream, rev, stamp))
                view._root = _build(chunks)
            if data["wanted"] is not None:
                pending = _words(data["wanted"])
                if len(pending) != 3:
                    raise Refused("malformed baseline request")
                view._wanted = pending
            if _nat(data["checksum"]) != view._checksum():
                raise Refused("viewport rank evidence disagrees with its checksum")
            return view
        except (TypeError, ValueError, KeyError) as error:
            raise Refused("invalid ranked viewport image") from error
