"""Custody and receiver-local substitution of a paid, unissued ground request."""
from calculus.generative_branch import rows
from calculus.notation import fields, nat, sequence
from . import generative_grants as grants, generative_publication as publication
from .capsule_store import digest, packed
from .environment_witness import insert
from .language import NativeKernel, decimal_text
from .vat import Refused


TEMPLATE = "paid-ground-template/1"
ALIAS = "paid-ground-template-alias/1"
SPECIALIZED = "ground-source-specialization/1"
OPS = frozenset({"seal-ground-template", "export-ground-template", "install-ground-template",
                 "specialize-ground-template", "quote-ground-specialization", "regraft-ground-template"})


def _match(left, right, message):
    if packed(left) != packed(right):
        raise Refused(message)


def _address(body):
    return {**body, "root": int(digest(body), 16)}


def _at(store, root):
    return store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))


def _local(store, root):
    item = _at(store, root)
    if not isinstance(item, dict) or item.get("world") != store.world or item.get("root") != root:
        raise Refused("expected a paid ground template at this vat and root")
    if item["kind"] == ALIAS:
        return item["template"]
    if item["kind"] == TEMPLATE:
        return item
    raise Refused("root does not hold a paid ground template")


def _worker(manifest, pinned=None):
    executable, local = publication._native_profile()
    publication._compatible(manifest["native"], local)
    if pinned is not None:
        publication._compatible(pinned, local)
    return NativeKernel(executable), local


def _audit(source, facts, pinned=None):
    worker, local = _worker(source["manifest"], pinned)
    answer = worker.packet([10, 0, *rows(facts), *source["image"]])
    if answer == [2]:
        raise Refused("source cut does not pay every lexical ticket of the template")
    if answer != [12]:
        raise Refused("native pre-issue audit refused the source template")
    return local


def _freeze(store, original, owner, standing, requested):
    paid = standing if requested is None else sequence(requested, "source audit grants")
    allowed = set(map(tuple, standing))
    rows(paid)
    if any(tuple(f) not in allowed for f in paid):
        raise Refused("requested audit grant is absent at the source owner's cut")
    paid = sorted(map(list, set(map(tuple, paid))))
    audit = _audit(original, paid)
    template = _address({"kind": TEMPLATE, "world": store.world, "publication": original,
                         "source_cut": {"owner": owner, "grants": paid, "execution": audit}})
    insert(store, template)
    return {"world": store.world, "root": template["root"], "publication": original["root"]}


def _validate(template):
    fields(template, ["kind", "world", "root", "publication", "source_cut"])
    owner = fields(template["source_cut"], ["owner", "grants", "execution"])["owner"]
    if (template["kind"] != TEMPLATE or not isinstance(owner, dict)
            or owner.get("format") != "scoped-ticket/1" or owner.get("world") != nat(template["world"])):
        raise Refused("invalid paid ground template or originating cut")
    _match(template, _address({k: v for k, v in template.items() if k != "root"}),
           "ground template differs from its content address")
    source = publication.validate_publication(template["publication"])
    if source["world"] != template["world"]:
        raise Refused("ground template is sealed outside the source publication's vat")
    _audit(source, sequence(template["source_cut"]["grants"], "source audit grants"), template["source_cut"]["execution"])
    return source


def _install(store, root, envelope):
    fields(envelope, ["world", "root", "template"])
    template = envelope["template"]
    _validate(template)
    if nat(envelope["world"]) == store.world:
        _match(template, _local(store, nat(envelope["root"])), "template differs from local custody")
    if template["world"] == store.world:
        _match(template, _at(store, template["root"]), "template differs from local author record")
    if (store.world, root) != (template["world"], template["root"]):
        insert(store, {"kind": ALIAS, "world": store.world, "root": root, "template": template})
    return {"world": store.world, "root": root, "origin": {"world": template["world"], "root": template["root"]}}


def _image(source, target, mapping, suffix, pinned=None):
    mapping = publication._words(mapping, "newest-first ground slot map")
    bits = publication._extend(suffix)
    worker, local = _worker(source["manifest"], pinned)
    words = worker.packet([
        10, 1, len(mapping), *mapping, len(bits), *map(int, bits),
        *rows(sequence(target, "oldest-first target declarations")), *source["image"]])
    if len(words) < 2 or words[0] != 13:
        raise Refused("native ground specialization refused the target telescope or slot map")
    return words[1:], local


def _derived(world, template, target, mapping, suffix, pinned=None):
    source = template["publication"]
    image, local = _image(source, target, mapping, suffix, pinned)
    # Keep the author's syntax and the complete checked reduction history.
    # A new specialization refers to its immediate parent, including an
    # already specialized parent. Each step is independently re-executable.
    body = {k: v for k, v in source.items() if k not in ("root", "ground")}
    body.update(kind=SPECIALIZED, world=world, image=image, clock=source["clock"] + suffix,
                manifest={"source": source["manifest"]["source"], "native": pinned or local},
                extension=source["extension"] + suffix, ground={"template": template,
                "rows": target, "map": mapping, "suffix": suffix})
    return _address(body)


def validate_publication(item):
    ground = fields(item.get("ground"), ["template", "rows", "map", "suffix"])
    _validate(ground["template"])
    native = fields(item.get("manifest"), ["source", "native"])["native"]
    expected = _derived(nat(item["world"]), ground["template"], ground["rows"], ground["map"], ground["suffix"], native)
    _match(item, expected, "specialized source differs from the native image or its custody evidence")
    return item


def replay(item, extension, regraft):
    if regraft is not None:
        raise Refused("a specialized publication needs an explicit ground slot map at its next cut")
    ground = item["ground"]
    return _image(ground["template"]["publication"], ground["rows"], ground["map"],
                  ground["suffix"] + list(extension), item["manifest"]["native"])[0]


def _specialize(store, req):
    from .generative_vat import _admit, _issue, _new
    template = _local(store, nat(req["root"]))
    owner = req["owner"]
    facts = grants.standing_facts(store, owner)
    item = _derived(store.world, template, req["rows"], req["map"], req["suffix"])
    origin = {"kind": SPECIALIZED, "world": template["world"], "root": template["root"]}
    if req["op"] == "quote-ground-specialization":
        worker, _ = _worker(item["manifest"])
        found = worker.packet([10, 2, *rows(facts), *item["image"]])
        if len(found) < 2 or found[0] != 14 or len(found) != 2 + 3 * found[1]:
            raise Refused("native inquiry refused the specialized ground image")
        return {"world": store.world, "parent": origin, "owner": owner, "publication": item["root"],
                "clock": item["clock"], "debts": [found[i:i+3] for i in range(2, len(found), 3)]}
    insert(store, item)
    if req["op"] == "regraft-ground-template":
        return _freeze(store, item, owner, facts, req.get("grants"))
    offer = _issue(item, facts)
    return _admit(store, req, nat(req["branch"]), _new(item, offer, owner, origin, None))


def handle(store, req):
    op = req["op"]
    if op == "seal-ground-template":
        fields(req, ["op", "publication", "owner"], ["grants"])
        with store.transaction():
            source = publication.at_root(store, nat(req["publication"]))
            live = grants.standing_facts(store, req["owner"])
            return _freeze(store, source, req["owner"], live, req.get("grants"))
    if op == "export-ground-template":
        fields(req, ["op", "root"])
        with store.transaction(read=True):
            root = nat(req["root"])
            return {"world": store.world, "root": root, "template": _local(store, root)}
    if op == "install-ground-template":
        fields(req, ["op", "root", "envelope"])
        with store.transaction():
            return _install(store, nat(req["root"]), req["envelope"])
    if op in ("specialize-ground-template", "quote-ground-specialization", "regraft-ground-template"):
        required = ["op", "root", "owner", "rows", "map", "suffix"]
        if op == "specialize-ground-template":
            required.append("branch")
        fields(req, required, ["grants"] if op == "regraft-ground-template" else [])
        with store.transaction(read=op == "quote-ground-specialization"):
            return _specialize(store, req)
    raise Refused("unknown ground template operation")
