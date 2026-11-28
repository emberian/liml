"""Ordered reply families over an actual result receipt and its reached journal.

Expressions have Nat or Bool type. The current receipt is VM row 0, followed
by chronological journal rows 1, 2, ... . Argument and result denote their
encoded words in the final two receipt columns. Each active binder asks for
one typed ground witness at the receiving cut.
"""

from dataclasses import dataclass

from .language import FIELDS
from .vat import Refused


def _nat(x):
    if type(x) is not int or x < 0:
        raise Refused("expected a natural family word")
    return x


def _seq(x, length=None):
    if not isinstance(x, (list, tuple)) or length is not None and len(x) != length:
        raise Refused("invalid family sequence or arity")
    return x


def _row(x):
    return tuple(_nat(n) for n in _seq(x, 8))


def plain_type(t):
    if t in ("Nat", "Bool"):
        return t
    tag, a, b = _seq(t, 3)
    if tag != "Pair":
        raise Refused("expected Nat, Bool, or a pair as a reply carrier")
    return ("Pair", plain_type(a), plain_type(b))


def plain_type_words(carrier):
    t = plain_type(carrier)
    if t == "Nat":
        return (0,)
    if t == "Bool":
        return (1,)
    return (2, *plain_type_words(t[1]), *plain_type_words(t[2]))


@dataclass(frozen=True)
class _Expr:
    tag: int
    args: tuple

    @property
    def kind(self):
        if self.tag in (1, 7):
            return "Bool"
        return self.args[1].kind if self.tag == 8 else "Nat"

    def source(self):
        if self.tag in (0, 1):
            return bool(self.args[0]) if self.tag == 1 else self.args[0]
        if self.tag in (2, 3):
            return ("arg", "result")[self.tag - 2]
        if self.tag == 4:
            return {"receipt": FIELDS[self.args[0]]}
        if self.tag == 5:
            return {"journal": [self.args[0], FIELDS[self.args[1]]]}
        return {("add", "eq", "if")[self.tag - 6]: [child.source() for child in self.args]}

    def words(self):
        if self.tag < 6:
            return (self.tag, *self.args)
        return (self.tag, *(n for child in self.args for n in child.words()))

    def tape(self):
        if self.tag in (0, 1):
            return (0, self.args[0])
        if self.tag in (2, 3):
            return (1, 0, self.tag + 4)
        if self.tag == 4:
            return (1, 0, self.args[0])
        if self.tag == 5:
            return (1, self.args[0] + 1, self.args[1])
        return (*(n for child in self.args for n in child.tape()), self.tag - 4)


def _combine(tag, children):
    a, b = children[:2]
    if (tag == 6 and a.kind == b.kind == "Nat" or tag == 7 and a.kind == b.kind or
            tag == 8 and a.kind == "Bool" and b.kind == children[2].kind):
        return _Expr(tag, tuple(children))
    raise Refused("ill-typed reply family expression")


def _column(name):
    if name not in FIELDS:
        raise Refused("unknown receipt column in reply family")
    return FIELDS.index(name)


def _expr(source):
    if isinstance(source, _Expr):
        return source
    if type(source) is bool:
        return _Expr(1, (int(source),))
    if type(source) is int:
        return _Expr(0, (_nat(source),))
    if source in ("arg", "result"):
        return _Expr(2 if source == "arg" else 3, ())
    if not isinstance(source, dict) or len(source) != 1:
        raise Refused("expected one reply family expression")
    name, value = next(iter(source.items()))
    if name == "receipt":
        return _Expr(4, (_column(value),))
    if name == "journal":
        index, col = _seq(value, 2)
        return _Expr(5, (_nat(index), _column(col)))
    if name in ("add", "eq", "if"):
        args = _seq(value, 3 if name == "if" else 2)
        return _combine(("add", "eq", "if").index(name) + 6, tuple(map(_expr, args)))
    raise Refused("unknown reply family expression")


def is_family(source):
    return isinstance(source, (list, tuple)) and len(source) > 0 and source[0] == "Family"


def family_type(source):
    tag, carrier, edition, entries = _seq(source, 4)
    if tag != "Family":
        raise Refused("expected a Family reply declaration")
    ids, cases = set(), []
    for entry in _seq(entries):
        i, when, root, question, witness = _seq(entry, 5)
        i = _nat(i)
        exprs = tuple(map(_expr, (when, root, question, witness)))
        if i in ids or tuple(e.kind for e in exprs) != ("Bool", "Nat", "Nat", "Nat"):
            raise Refused("family cases need unique ids, a Boolean guard and three naturals")
        cases.append((i, *exprs))
        ids.add(i)
    return ("Family", plain_type(carrier), _nat(edition), tuple(cases))


def carrier_type(reply):
    return family_type(reply)[1] if is_family(reply) else plain_type(reply)


def family_source(family):
    tag, carrier, edition, cases = family_type(family)

    def source_type(t):
        return ["Pair", source_type(t[1]), source_type(t[2])] if isinstance(t, tuple) else t

    return [tag, source_type(carrier), edition,
            [[i, *(expr.source() for expr in exprs)] for i, *exprs in cases]]


def family_words(family):
    _, carrier, edition, cases = family_type(family)
    words = [3, *plain_type_words(carrier), edition, len(cases)]
    for i, *exprs in cases:
        words.append(i)
        for expr in exprs:
            words.extend(expr.words())
    return tuple(words)


def read_family(word, read_carrier):
    """Consume one family after tag 3; the enclosing decoder checks its own EOF."""
    def read_expr():
        tag = _nat(word())
        if tag == 0:
            return _Expr(0, (_nat(word()),))
        if tag == 1:
            b = _nat(word())
            if b > 1:
                raise Refused("invalid Boolean literal in family")
            return _Expr(1, (b,))
        if tag in (2, 3):
            return _Expr(tag, ())
        if tag in (4, 5):
            indices = (_nat(word()),) if tag == 4 else (_nat(word()), _nat(word()))
            if indices[-1] >= len(FIELDS):
                raise Refused("invalid receipt column in family")
            return _Expr(tag, indices)
        if tag in (6, 7, 8):
            return _combine(tag, tuple(read_expr() for _ in range(3 if tag == 8 else 2)))
        raise Refused("unknown family expression tag")

    carrier, edition, count = read_carrier(), _nat(word()), _nat(word())
    cases = [(_nat(word()), *(read_expr() for _ in range(4))) for _ in range(count)]
    return family_type(("Family", carrier, edition, cases))


def extends(old, new):
    """A later edition preserves every old case, including its name and literal code."""
    _, base, version, prior = family_type(old)
    _, target, revision, cases = family_type(new)
    return base == target and version < revision and cases[:len(prior)] == prior


def specialize(kernel, family, row, journal):
    """Evaluate a family at its addressed result; inactive slots have no demands."""
    from .operation_program import decode_value

    _, carrier, _, cases = family_type(family)
    rows = (_row(row), *(_row(r) for r in journal))
    # Direct archive reads do not pass through Session's typed handler.
    decode_value(carrier, rows[0][7])
    slots = []
    for case_id, when, *triple in cases:
        if kernel.evaluate(rows, when.tape()):
            slots.append((case_id, *(kernel.evaluate(rows, expr.tape()) for expr in triple)))
    return tuple(slots)


@dataclass(frozen=True)
class FamilyCheck:
    slots: tuple
    missing: tuple
    proof: tuple | None


def _family_subject(kernel, family, row, journal):
    family = family_type(family)
    row = _row(row)
    journal = tuple(_row(entry) for entry in journal)
    slots = specialize(kernel, family, row, journal)
    source = family_words(family)
    words = (1, len(source), *source, *row, len(journal),
             *(word for entry in journal for word in entry), len(slots),
             *(word for slot in slots for word in slot))
    return slots, words


def current_grounds(kernel, slots, facts):
    """Return distinct required and unpaid triples, in their first active site order."""
    # Resolve the runtime dependency after the vat and its source forms load.
    from calculus.check import check

    cut = []
    for triple in facts:
        if not isinstance(triple, (list, tuple)) or len(triple) != 3:
            raise Refused("family evidence requires ground fact triples")
        cut.append([_nat(n) for n in triple])

    required = tuple(dict.fromkeys(tuple(slot[1:]) for slot in slots))
    missing = []
    for root, question, witness in required:
        fact = [root, question, witness]
        judgment = {"op": "check", "context": [], "facts": cut, "term": {"known": fact},
                    "type": {"ground": [{"lit": root}, {"lit": question}]}}
        if not check(judgment, kernel=kernel)["accepted"]:
            missing.append((root, question, witness))
    return required, tuple(missing)


def _family_admission(kernel, slots, words, facts):
    _, missing = current_grounds(kernel, slots, facts)
    return FamilyCheck(slots, missing, None if missing else words)


def assess(kernel, family, row, journal, facts):
    """Check each distinct active ground at the current cut in first-use order."""
    slots, words = _family_subject(kernel, family, row, journal)
    return _family_admission(kernel, slots, words, facts)


def reopen(kernel, proof, family, row, journal, facts):
    """Reconstruct the archived judgment at the expected invocation, then check its current evidence."""
    if not isinstance(proof, (list, tuple)):
        raise Refused("expected a family proof word sequence")
    archived = tuple(_nat(word) for word in proof)
    slots, words = _family_subject(kernel, family, row, journal)
    if archived != words:
        raise Refused("family proof differs from the expected source, receipt, journal or active slots")
    return _family_admission(kernel, slots, words, facts)
