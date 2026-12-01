"""Trusted-vat transfer of a section's explicitly exportable local interface.

Sealing discloses the whole ordered roster and all granted sparse path indices.
The digest pins the image bytes. The addressed donor vat and the trusted relay
supply provenance. A receiving sponsor governs local use after the donor goes
offline. Installation intersects the donor and sponsor method grants. Onward
export requires portability from both and access to slot and member. The only
source address on a later seal is its immediate issuing world and root.

The transferred artifact describes query answers. Applications install their
own detail callbacks, and writes require a current local writer grant.
"""

from calculus.notation import fields, nat, sequence
from . import section_view
from .capsule_store import digest
from .section_view_native import METHOD_CODES
from .vat import Refused


FORMAT = "section-interface/1"
SLOT, MEMBER, READING, ORIGIN, STEP = (METHOD_CODES[name] for name in
                                      ("slot", "member", "reading", "origin", "step"))


def _release(rows, methods):
    return [[name, code if READING in methods else 0, handle if ORIGIN in methods else None,
             sorted(steps) if STEP in methods else []] for name, code, handle, steps in rows]


def _open(envelope, donor):
    fields(envelope, ["image", "sha256"])
    image = fields(envelope["image"], ["format", "donor", "methods", "portable", "rows"])
    pin = [nat(n) for n in sequence(image["donor"], "pinned donor address", 2)]
    if (image["format"] != FORMAT or pin != donor or image["portable"] is not True or
            digest(image) != envelope["sha256"]):
        raise Refused("invalid sealed section interface")

    methods = [nat(n) for n in sequence(image["methods"], "exported method grants")]
    if methods != sorted(set(methods)) or not {SLOT, MEMBER} <= set(methods) <= set(METHOD_CODES.values()):
        raise Refused("invalid portable section method grants")
    names = set()
    for row in sequence(image["rows"], "sealed public roster"):
        alias, value, handle, path = sequence(row, "sealed public row", 4)
        name, code = nat(alias), nat(value)
        if name in names or code > 4 or (READING not in methods and code != 0):
            raise Refused("invalid public name or reading in sealed interface")
        names.add(name)
        if handle is not None:
            nat(handle)
            if ORIGIN not in methods:
                raise Refused("sealed origin lacks an origin grant")
        previous = -1
        for step in sequence(path, "sealed public path"):
            index, label = sequence(step, "sealed public step", 2)
            nat(label)
            if STEP not in methods or nat(index) <= previous:
                raise Refused("sealed steps require a grant and strictly increasing local indices")
            previous = index
    return image


def _seal(store, req):
    fields(req, ["op", "root"])
    root = nat(req["root"])
    with store.transaction(read=True):
        binding = section_view._current(store, store.world, root)
        methods = sorted(section_view.allowed(binding))
        if binding.get("portable") is not True or SLOT not in methods or MEMBER not in methods:
            raise Refused("export requires portability and both roster methods")
        image = {"format": FORMAT, "donor": [store.world, root], "methods": methods,
                 "portable": True, "rows": _release(binding["rows"], methods)}
    return {"image": image, "sha256": digest(image)}


def _install(store, req):
    fields(req, ["op", "root", "sponsor", "donor", "envelope"])
    root, sponsor = nat(req["root"]), nat(req["sponsor"])
    donor = [nat(n) for n in sequence(req["donor"], "addressed donor", 2)]
    envelope = req["envelope"]
    image = _open(envelope, donor)
    local = section_view._current(store, store.world, sponsor)
    ceiling = set(section_view.allowed(local))
    methods = [m for m in image["methods"] if m in ceiling]
    # A sponsor root's binding is immutable. save rechecks this exact owner
    # under the writer lock, including on a retry after sponsor revocation.
    binding = {"owner": local["owner"], "sponsor": sponsor, "methods": methods,
               "portable": local.get("portable") is True, "donor": donor, "interface_sha256": envelope["sha256"]}
    return section_view.save(store, root, binding, _release(image["rows"], methods))


def handle(store, req):
    return {"seal-section-interface": _seal, "install-section-interface": _install}[req["op"]](store, req)


def copy(mesh, world, root, target, as_root, sponsor):
    """Obtain a seal from its addressed live custodian and install it under a local sponsor."""
    donor = [nat(world), nat(root)]
    target, as_root, sponsor = nat(target), nat(as_root), nat(sponsor)
    envelope = mesh._send(world, {"op": "seal-section-interface", "root": root})
    if envelope["image"]["donor"] != donor:
        raise Refused("section interface did not come from its addressed donor")
    return mesh._send(target, {"op": "install-section-interface", "root": as_root, "sponsor": sponsor,
                               "donor": donor, "envelope": envelope})
