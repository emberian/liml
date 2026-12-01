"""Portable, immutable circle observations and their receiver-checked continuations.

`publish-circle-warrant` takes a suspension (case, input, path, cut), an
ordered list of {cut, modulus} observations and a typed continuation.
The ground for an observation is [local_root, first_occurrence, value].
The value is a nonnegative residue for a positive modulus, or the signed
ticket encoded as 0, -1, 1, -2, 2, ... mapped to 0, 1, 2, 3, 4, ...

With n observations the continuation sees the n numeral readings in slots
0..n-1, their n Ground witnesses in slots n..2n-1 and the local root in slot
2n. Its result type is "Nat" or {"claim": i} for a ground at that reading.
The callback's evidence relation contains just its observation grounds.
Literal proof references in its code therefore recheck against this new
relation. A returned judgment describes the receiving cut at read time.
"""
from calculus import circle_transport
from calculus.check import check
from calculus.notation import fields, nat, sequence
from .growing_requests import current_cut, packed
from .language import decimal_text


def _root(store, root):
    return store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))


def _remember(store, root, image):
    existing = _root(store, root)
    if existing is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (decimal_text(root), packed(image)))
    elif packed(existing) != packed(image):
        raise ValueError("immutable root already has different contents")


def _claims(claims, through):
    result = []
    for row in sequence(claims, "circle observations"):
        fields(row, ["cut", "modulus"])
        cut, modulus = nat(row["cut"]), nat(row["modulus"])
        if cut > through:
            raise ValueError("observation lies beyond the captured circle cut")
        result.append((cut, modulus))
    return result


def _grounds(root, claims, frame):
    # A repeated observation binds the same ground, even when read twice.
    first = {}
    facts = []
    for index, (cut, modulus) in enumerate(claims):
        ticket = frame["trace"][cut - 1] if cut else frame["input"]
        if modulus:
            value = ticket % modulus
        else:
            value = 2 * ticket if ticket >= 0 else -2 * ticket - 1
        facts.append([root, first.setdefault((cut, modulus), index), value])
    return facts


def _type(root, key):
    return {"ground": [root, {"lit": key}]}


def _run(store, program, root, facts):
    """Supply both numeral readings and actual ground witnesses to opcode 20.

    In a telescope each type sees only the older binders to its right.
    The oldest variable is the local root, so the same term can run at an alias.
    """
    fields(program, ["term", "type"])
    count = len(facts)
    root_var = {"var": 2 * count}
    root_lit = {"lit": root}
    result = concrete = program["type"]
    if result != "Nat":
        fields(result, ["claim"])
        index = nat(result["claim"])
        if index >= count:
            raise ValueError("return type refers to a missing circle observation")
        result, concrete = (_type(r, facts[index][1]) for r in (root_var, root_lit))
    ground_types = [_type({"var": count - i - 1}, row[1]) for i, row in enumerate(facts)]
    quote = {"context": ["Nat"] * count + ground_types + ["Nat"], "term": program["term"], "type": result}
    arguments = ([{"lit": row[2]} for row in facts] + [{"known": row} for row in facts] + [root_lit])
    return check(dict(op="run", context=[], quote=quote, arguments=arguments,
                      type=concrete, facts=facts), kernel=store.kernel)


def _missing(store, required, cut):
    missing = []
    for root, key, value in dict.fromkeys(map(tuple, required)):
        row = [root, key, value]
        judgment = dict(op="check", context=[], term={"known": row},
                        type=_type({"lit": root}, key), facts=cut["facts"])
        if not check(judgment, kernel=store.kernel)["accepted"]:
            missing.append(row)
    return missing


def publish(store, req):
    fields(req, ["op", "root", "case", "input", "path", "cut", "claims", "continuation"])
    root = nat(req["root"])
    capture = {k: req[k] for k in ("case", "input", "path", "cut")}
    verdict = circle_transport.check(dict(op="suspend", **capture))
    if not verdict["accepted"]:
        raise ValueError("invalid circle suspension")
    frame = verdict["frame"]
    claims = _claims(req["claims"], frame["cut"])
    subject = dict(kind="circle-warrant", origin=dict(world=store.world, root=root),
                   frame=frame, claims=req["claims"], continuation=req["continuation"])
    existing = _root(store, root)
    if existing is not None:
        if packed({k: v for k, v in existing.items() if k != "capture"}) != packed(subject):
            raise ValueError("immutable root already has different contents")
        return dict(status="published", **existing["capture"])
    cut = current_cut(store)
    grounds = _grounds(root, claims, frame)
    missing = _missing(store, grounds, cut)
    if missing:
        return dict(status="missing-facts", cut_version=cut["version"], missing=missing)
    result = _run(store, req["continuation"], root, grounds)
    if not result["accepted"]:
        raise ValueError("circle continuation failed its declared type and captured premises")
    capture = dict(cut_version=cut["version"], value=result["value"], type=result["type"])
    _remember(store, root, dict(subject, capture=capture))
    return dict(status="published", **capture)


def install(store, req):
    """Private trusted-member handoff. The router reads the originating root itself."""
    fields(req, ["op", "root", "image"])
    image = fields(req["image"], ["kind", "origin", "frame", "claims", "continuation", "capture"])
    origin = fields(image["origin"], ["world", "root"])
    source_root = nat(origin["root"])
    nat(origin["world"])
    if image["kind"] != "circle-warrant":
        raise ValueError("expected a circle warrant publication")
    if not circle_transport.check(dict(op="verify", frame=image["frame"]))["accepted"]:
        raise ValueError("corrupt circle warrant frame")
    claims = _claims(image["claims"], image["frame"]["cut"])
    capture = fields(image["capture"], ["cut_version", "value", "type"])
    nat(capture["cut_version"])
    result = _run(store, image["continuation"], source_root, _grounds(source_root, claims, image["frame"]))
    if not result["accepted"] or packed([result["value"], result["type"]]) != packed([capture["value"], capture["type"]]):
        raise ValueError("source continuation receipt does not replay")
    _remember(store, nat(req["root"]), image)
    return image["origin"]


def judge(store, req):
    fields(req, ["op", "root", "case"])
    root = nat(req["root"])
    image = _root(store, root)
    if image is None or image["kind"] != "circle-warrant":
        raise ValueError("unknown local circle warrant")
    old, law = image["frame"], req["case"]
    claims = _claims(image["claims"], old["cut"])
    through = circle_transport.check(dict(op="reframe", frame=old, case=law, cut=old["cut"]))
    if not through["accepted"]:
        raise ValueError("stored circle warrant failed replay")
    new = through["frame"]
    # Ask the signed worker once per observable. Replay separately supplies the
    # actual post-turn values, which determine Ground's concrete witness code.
    groups = {}
    for k, modulus in claims:
        groups.setdefault(modulus, []).append(k)
    lost = set()
    for modulus, cuts in groups.items():
        result = circle_transport.check(dict(op="losses", frame=old, case=law, modulus=modulus, cuts=cuts))
        if not result["accepted"]:
            raise ValueError("stored circle observations failed replay")
        lost.update((k, modulus) for k in result["losses"])
    source, target = _grounds(root, claims, old), _grounds(root, claims, new)
    changed = [i for i, point in enumerate(claims) if point in lost]
    if changed != [i for i, (a, b) in enumerate(zip(source, target)) if a != b]:
        raise RuntimeError("circle ground encoding disagrees with native observation loss")
    cut = current_cut(store)
    missing = _missing(store, target, cut)
    receipt = dict(origin=image["origin"], root=root, frame=new, cut_version=cut["version"],
                   changed=changed, grounds=target, missing=missing)
    if missing:
        return dict(receipt, status="missing-facts")
    result = _run(store, image["continuation"], root, target)
    if not result["accepted"]:
        return dict(receipt, status="continuation-refused")
    return dict(receipt, status="returned", value=result["value"], type=result["type"])
