"""Encode a live scoped wait and the three controls its receiving vat can interpret.

An offer retains the store ticket, the suspended logical turn, its current
ground residual and the receiver's applicable edition catalog. The source
and each editable operand survive a signal/event round trip as natural words.
Operational use requires a freshly reopened offer at the receiving vat.
"""
from dataclasses import dataclass

from calculus.notation import fields, nat, sequence
from . import json_words
from .scoped_family import extends, family_source, family_type, family_words, read_family
from .vat import Refused


def _text(value):
    # The leading byte preserves empty strings and leading NULs.
    return int.from_bytes(b"\1" + value.encode("utf-8"), "big")


def _write(value):
    if value is None:
        yield 0
    elif type(value) is bool:
        yield 2 if value else 1
    elif type(value) is int and value >= 0:
        yield 3
        yield value
    elif isinstance(value, str):
        yield 4
        yield _text(value)
    elif isinstance(value, list):
        yield 5
        yield len(value)
        for item in value:
            yield from _write(item)
    elif isinstance(value, dict) and all(isinstance(k, str) for k in value):
        yield 6
        yield len(value)
        for key in sorted(value):
            yield _text(key)
            yield from _write(value[key])
    else:
        raise Refused("invalid value in scoped wait record")


class _Reader:
    def __init__(self, words):
        if not isinstance(words, (list, tuple)):
            raise Refused("a scoped interaction needs a word sequence")
        self.words = words
        self.pos = 0

    def word(self):
        if self.pos >= len(self.words):
            raise Refused("truncated scoped interaction")
        value = nat(self.words[self.pos])
        self.pos += 1
        return value

    def take(self, size):
        if size > len(self.words) - self.pos:
            raise Refused("truncated scoped interaction field")
        self.pos += size
        return self.words[self.pos - size:self.pos]

    def text(self):
        n = self.word()
        raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
        if not raw.startswith(b"\1"):
            raise Refused("noncanonical scoped text")
        try:
            return raw[1:].decode("utf-8")
        except UnicodeDecodeError as error:
            raise Refused("invalid UTF-8 in scoped text") from error

    def value(self):
        tag = self.word()
        if tag < 3:
            return (None, False, True)[tag]
        if tag == 3:
            return self.word()
        if tag == 4:
            return self.text()
        if tag == 5:
            return [self.value() for _ in range(self.word())]
        if tag == 6:
            result, previous = {}, None
            for _ in range(self.word()):
                key = self.text()
                if previous is not None and key <= previous:
                    raise Refused("scoped record keys must be strictly increasing")
                result[key] = self.value()
                previous = key
            return result
        raise Refused("unknown scoped record constructor")

    def end(self):
        if self.pos != len(self.words):
            raise Refused("trailing scoped interaction words")


def _ticket(head):
    value = fields(head["ticket"], ["format", "world", "branch", "revision", "epoch", "origin",
                                   "image", "authority"], ["lineage", "ground_payments"])
    if value["format"] != "scoped-ticket/1" or nat(head["revision"]) != nat(value["revision"]):
        raise Refused("wait revision differs from its scoped ticket")
    for k in ("world", "branch", "epoch"):
        nat(value[k])
    if value["origin"] is not None:
        for word in fields(value["origin"], ["world", "branch", "root"]).values():
            nat(word)
    for k in ("image", "authority", "lineage", "ground_payments"):
        if k in value:
            s = value[k]
            if not isinstance(s, str) or len(s) != 64 or any(c not in "0123456789abcdef" for c in s):
                raise Refused("invalid hash in scoped store ticket")
    return tuple(_write(value))


def _wait_family(tree):
    """Invert asdict(FamilyWait)'s expression representation through the family codec."""
    from .scoped_family import plain_type, read_family

    def code(expr):
        fields(expr, ["tag", "args"])
        tag = nat(expr["tag"])
        arities = (1, 1, 0, 0, 1, 2, 2, 2, 3)
        if tag >= len(arities):
            raise Refused("invalid expression tag in the waiting family")
        args = sequence(expr["args"], "family expression operands", arities[tag])
        yield tag
        if tag < 6:
            yield from map(nat, args)
        else:
            for child in args:
                yield from code(child)

    tag, carrier, edition, cases = sequence(tree, "waiting family", 4)
    if tag != "Family":
        raise Refused("a family wait must name a dependent reply")
    cases = sequence(cases, "family cases")
    words = [nat(edition), len(cases)]
    for case in cases:
        case_id, *expressions = sequence(case, "family case", 5)
        words.append(nat(case_id))
        for expr in expressions:
            words.extend(code(expr))
    return read_family(iter(words).__next__, lambda: plain_type(carrier))


def _wait(head):
    """Check the wire shapes and the internal links of a reopened wait."""
    from .operation_program import decode_value
    from .scoped_family import extends, family_type
    from .scoped_operations import Address, Operation, _pair

    def words(data, size=None):
        return tuple(nat(w) for w in sequence(data, "wait words", size))

    def address(data):
        fields(data, ["vat", "branch"])
        return Address(nat(data["vat"]), nat(data["branch"]))

    event = fields(head["event"], ["invocation", "row", "family", "journal", "claims", "missing"])
    row = words(event["row"], 8)
    journal = tuple(words(x, 8) for x in sequence(event["journal"], "reached journal"))
    via = fields(event["invocation"], ["binding", "question", "outward"])
    pending = sequence(head["pending"], "pending calls")
    if not pending or json_words.dumps(pending[-1], sort_keys=True) != json_words.dumps(via, sort_keys=True):
        raise Refused("family wait refers to a different suspended call")
    binding = fields(via["binding"], ["operation", "provider", "epoch"])
    op = fields(binding["operation"], ["issuer", "serial", "argument", "result"])
    original = _wait_family(op["result"])
    operation = Operation(address(op["issuer"]), nat(op["serial"]), op["argument"], original)
    provider = address(binding["provider"])
    transit = fields(via["outward"], ["sender", "recipient", "route", "cursor", "words"])
    sender = address(transit["sender"])
    question = words(via["question"], 7)
    sent = words(transit["words"])
    if (question != row[:7] or question[:2] != (sender.vat, sender.branch) or
            question[3:6] != (provider.vat, _pair(provider.branch, nat(binding["epoch"])), operation.method) or
            address(transit["recipient"]) != provider or len(sent) < 8 or sent[:7] != question or
            sent[7] > len(journal) or len(sent) != 8 + 8 * sent[7] or
            sent[8:] != tuple(n for entry in journal[:sent[7]] for n in entry)):
        raise Refused("family wait row or inherited journal differs from the addressed invocation")
    fields(transit["route"], ["provider", "sink", "slot", "epoch", "origin"])
    from .interaction_net import Route
    Route(**transit["route"])
    nat(transit["cursor"])
    family = _wait_family(event["family"])
    if original != family and not extends(original, family):
        raise Refused("active edition changes the declaration at this invocation")
    if "edition" in head and family_type(head["edition"]) != family:
        raise Refused("edition recorded by this turn differs from the waiting reply")
    decode_value(operation.argument, row[6])
    decode_value(family[1], row[7])
    claims = tuple(words(c, 4) for c in sequence(event["claims"], "active family cases"))
    ids = tuple(c[0] for c in claims)
    active = set(ids)
    if ids != tuple(c[0] for c in family[3] if c[0] in active):
        raise Refused("active case names differ from the declared family order")
    demands = tuple(dict.fromkeys(c[1:] for c in claims))
    missing = tuple(words(x, 3) for x in sequence(event["missing"], "missing grounds"))
    missing_set = set(missing)
    if not missing or missing != tuple(x for x in demands if x in missing_set):
        raise Refused("a wait needs an ordered subset of its distinct demanded grounds")
    recorded, = sequence(head["family_reads"], "captured receiving cut", 1)
    fields(recorded, ["requested", "present"])
    requested = tuple(words(x, 3) for x in sequence(recorded["requested"], "requested grounds"))
    present = tuple(words(x, 3) for x in sequence(recorded["present"], "present grounds"))
    if requested != demands or present != tuple(x for x in demands if x not in missing_set):
        raise Refused("missing grounds disagree with the recorded receiving cut")
    return family, row, journal, claims, missing


@dataclass(frozen=True)
class Offer:
    # Canonical complete store observation, including original nested transports.
    _head: tuple
    _ticket: tuple
    family: tuple
    row: tuple
    journal: tuple
    claims: tuple
    missing: tuple
    editions: tuple

    @property
    def ticket(self):
        return _Reader(self._ticket).value()

    def words(self):
        out = [70, 1, *self._head, len(self.editions)]
        for name, family in self.editions:
            out.extend((name, *family_words(family)))
        return tuple(out)

    def fact(self, case_id):
        case_id = nat(case_id)
        for label, *triple in self.claims:
            if label == case_id and tuple(triple) in self.missing:
                return tuple(triple)
        raise Refused("requested site does not name a currently missing ground")

    def edition(self, name):
        name = nat(name)
        for key, family in self.editions:
            if key == name:
                return family_source(family)
        raise Refused("requested edition is outside the receiving catalog")


def capture(observation, catalog=()):
    """Project a real reopen-scoped response requested with residual=true."""
    if not isinstance(observation, dict) or "status" not in observation:
        raise Refused("expected a scoped store observation")
    if observation["status"] != "family-wait":
        if observation["status"] not in ("started", "asked", "answered", "done"):
            raise Refused("unknown scoped store status")
        return None
    fields(observation, ["status", "ticket", "revision", "event", "pending", "grants", "transits",
                         "family_reads", "residual"], ["edition", "local_grant_receipt", "duplicate"])
    if "duplicate" in observation and type(observation["duplicate"]) is not bool:
        raise Refused("invalid duplicate flag on scoped observation")
    # The duplicate bit describes delivery of a response. The ticket and
    # semantic subject remain identical when an authorized operation retries.
    head = {k: v for k, v in observation.items() if k != "duplicate"}
    ticket = _ticket(head)
    family, row, journal, claims, _ = _wait(head)
    residual = fields(head["residual"], ["required", "missing"])
    required, missing = [tuple(tuple(nat(n) for n in sequence(x, "ground", 3))
                               for x in sequence(residual[k], k)) for k in ("required", "missing")]
    if required != tuple(dict.fromkeys(c[1:] for c in claims)) or missing != tuple(
            x for x in required if x in set(missing)):
        raise Refused("current residual differs from the parked family claims")
    names = set()
    editions = []
    for entry in (catalog.items() if isinstance(catalog, dict) else catalog):
        if not isinstance(entry, (tuple, list)) or len(entry) != 2:
            raise Refused("edition catalog entries need a name and family")
        name, target = nat(entry[0]), family_type(entry[1])
        if name in names:
            raise Refused("duplicate edition name")
        names.add(name)
        if extends(family, target):
            editions.append((name, target))
    return Offer(tuple(_write(head)), ticket, family, row, journal, claims, missing, tuple(sorted(editions)))


def decode_offer(words):
    reader = _Reader(words)
    if (reader.word(), reader.word()) != (70, 1):
        raise Refused("invalid scoped offer header")
    head = reader.value()

    def carrier():
        tag = reader.word()
        if tag in (0, 1):
            return ("Nat", "Bool")[tag]
        if tag == 2:
            return ("Pair", carrier(), carrier())
        raise Refused("invalid catalog reply carrier")

    editions = []
    for _ in range(reader.word()):
        name = reader.word()
        if reader.word() != 3:
            raise Refused("an edition must encode a complete family")
        editions.append((name, read_family(reader.word, carrier)))
    reader.end()
    result = capture(head, editions)
    if result is None or editions != list(result.editions) or "duplicate" in head:
        raise Refused("noncanonical scoped offer")
    return result


@dataclass(frozen=True)
class RequestSite:
    case_id: int


@dataclass(frozen=True)
class AdoptEdition:
    name: int


@dataclass(frozen=True)
class Resume:
    pass


def _action_words(offer, action):
    if isinstance(action, RequestSite):
        offer.fact(action.case_id)
        return (0, action.case_id)
    if isinstance(action, AdoptEdition):
        offer.edition(action.name)
        return (1, action.name)
    if isinstance(action, Resume):
        return (2,)
    raise Refused("unknown scoped edit action")


def edit_words(offer, action):
    words = offer.words()
    return (71, 1, len(words), *words, *_action_words(offer, action))


def decode_edit(words):
    reader = _Reader(words)
    if (reader.word(), reader.word()) != (71, 1):
        raise Refused("invalid scoped edit header")
    offer = decode_offer(reader.take(reader.word()))
    tag = reader.word()
    if tag == 0:
        action = RequestSite(reader.word())
    elif tag == 1:
        action = AdoptEdition(reader.word())
    elif tag == 2:
        action = Resume()
    else:
        raise Refused("unknown scoped edit tag")
    reader.end()
    _action_words(offer, action)
    return offer, action


def resolve(current, words):
    """Resolve only against the receiver's fresh offer, including its complete store ticket."""
    offered, action = decode_edit(words)
    if not isinstance(current, Offer) or offered != current:
        raise Refused("scoped edit names a stale or foreign offer")
    return action
