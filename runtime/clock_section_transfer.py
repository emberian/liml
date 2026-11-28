"""Trusted-mesh custody and receiver-authored interpretations of finite section evidence."""
from cake.word_worker import WordWorker
from calculus.notation import fields, nat, sequence
from . import clock_port, clock_section, environment_witness, observation_arena, section_join
from .capsule_store import digest
from .presented_clock import PresentedClock, comparison
from .vat import Refused


IMAGE = "clock-section-export/1"
ASSET = "received-clock-section/1"
ALIGNMENT = "clock-section-alignment/1"


def _sha(value):
    if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise Refused("invalid section content address")
    return value


def _domain(store, port):
    spec = port["source"]["after"]
    game, table, clock = clock_port._view(store, spec)
    stencil = digest(game)
    # Opaque ordinal identities commit the full scoped row and its position.
    # A frustum grant does not export hidden occurrence values.
    coordinates = [digest([stencil, spec["axis"], i, row]) for i, row in enumerate(table["pairs"])]
    return {"survey": [game["world"], game["root"], stencil], "axis": spec["axis"],
            "charts": spec.get("charts", list(range(len(game["charts"])))), "equations": spec["equations"],
            "coordinates": coordinates, "moves": [clock.moves[i] for i in range(1, clock.letters + 1)],
            "partition": port["quotient_certificates"][1], "view": clock_section._view_key(store, spec)}


def _open_domain(domain):
    fields(domain, ["survey", "axis", "charts", "equations", "coordinates", "moves", "partition", "view"])
    world, root, stencil = sequence(domain["survey"], "exported survey pin", 3)
    view = digest([nat(world), nat(root), _sha(stencil), domain["axis"], domain["charts"], domain["equations"]])
    charts = [nat(c) for c in sequence(domain["charts"], "source chart selection")]
    coords = [_sha(c) for c in sequence(domain["coordinates"], "physical occurrence commitments")]
    if (domain["axis"] not in ("middle", "end") or domain["view"] != view or len(set(coords)) != len(coords)
            or len(charts) != len(domain["moves"])):
        raise Refused("section domain differs from its rooted physical interpretation")
    clock = PresentedClock(len(coords), domain["moves"], domain["equations"])
    cert = domain["partition"]
    if not clock.check_partition(cert) or clock.classes != cert["classes"]:
        raise Refused("invalid partition of the transferred clock")
    with WordWorker("clockPartitionWorker", "CLOCK_PARTITION_WORKER", [37, 1]) as checker:
        if checker.exchange(clock.partition_packet(cert)) != [1]:
            raise Refused("CakeML rejected the transferred domain partition")
    return clock


def _hops(proof):
    route = [nat(k) for k in sequence(proof["route"], "section proof route")]
    if "hops" not in proof:
        return [[proof["world"], k] for k in route]
    hops = [[nat(w), nat(r)] for w, r in (sequence(h, "addressed route step", 2)
                                         for h in sequence(proof["hops"], "addressed route"))]
    if [r for _, r in hops] != route:
        raise Refused("the section route and its world-addressed steps disagree")
    return hops


def _check_image(image, donor):
    fields(image, ["kind", "donor", "section_sha256", "domain", "selected", "rows", "proofs"])
    pin = [nat(k) for k in sequence(image["donor"], "exporting world and root", 2)]
    if image["kind"] != IMAGE or pin != donor:
        raise Refused("clock section image is outside the donor's custody")
    _sha(image["section_sha256"])
    clock = _open_domain(image["domain"])
    if image["domain"]["survey"][0] != donor[0]:
        raise Refused("the physical clock is outside the donor's custody")
    selected = {clock.point(x) for x in sequence(image["selected"], "admitted source classes")}
    if any(clock.classes[x] != x for x in selected):
        raise Refused("frustum grant did not name a source representative")
    referenced = set()
    for row in sequence(image["rows"], "admitted clock rows"):
        point, bit, token = sequence(row, "admitted clock row", 3)
        if clock.classes[clock.point(point)] not in selected or nat(bit) > 1:
            raise Refused("an exported support falls outside the donor's grant")
        referenced.add(_sha(token))
    proofs = image["proofs"]
    if not isinstance(proofs, dict) or referenced != set(proofs):
        raise Refused("export must bind exactly the admitted proof documents")
    for token, proof in proofs.items():
        if digest(proof) != token:
            raise Refused("exported proof differs from its admitted citation")
        kind = nat(proof["kind"])
        extra = ["method", "leaf", "receipt", "event"] if kind == 1 else []
        fields(proof, ["kind", "world", "root", "occurrence", "route", *extra], ["hops"])
        if kind > 1 or (kind == 1 and not isinstance(proof["method"], str)):
            raise Refused("unknown section receipt origin")
        for key in ["world", "root", "occurrence", *(["leaf", "receipt", "event"] if kind else [])]:
            nat(proof[key])
        if proof["route"] and "hops" not in proof and proof["world"] != donor[0]:
            raise Refused("a foreign proof must preserve the world of every route step")
        _hops(proof)
    return clock


def _export(store, req):
    fields(req, ["op", "root"])
    root = nat(req["root"])
    with store.transaction(read=True):
        item = observation_arena.at_root(store, store.world, root, clock_section.KIND)
        observation_arena._current(store, item["owner"])
        port = clock_section._port(store, item["port"])
        domain = _domain(store, port)
        if item["view"] != domain["view"] or item["labels"] != domain["partition"]["classes"]:
            raise Refused("the section and its exporting port have different physical domains")
        selected = [c for c in item["classes"] if c["selected"]]
        rows = [row for c in selected for row in c["rows"]]
        image = {"kind": IMAGE, "donor": [store.world, root], "section_sha256": digest(item),
                 "domain": domain, "selected": [c["representative"] for c in selected], "rows": rows,
                 "proofs": {t: item["proofs"][t] for _, _, t in rows}}
    return {"image": image, "sha256": digest(image)}


def _install(store, req):
    fields(req, ["op", "root", "donor", "envelope"])
    root = nat(req["root"])
    donor = [nat(n) for n in sequence(req["donor"], "section custodian", 2)]
    envelope = fields(req["envelope"], ["image", "sha256"])
    stamp = _sha(envelope["sha256"])
    if digest(envelope["image"]) != stamp:
        raise Refused("section envelope differs from the donor's content address")
    _check_image(envelope["image"], donor)
    item = {"kind": ASSET, "world": store.world, "root": root, "donor": donor, **envelope}
    with store.transaction():
        environment_witness.insert(store, item)
    return {"world": store.world, "root": root, "donor": donor, "sha256": stamp}


def _asset(store, root):
    item = observation_arena.at_root(store, store.world, nat(root), ASSET)
    if digest(item["image"]) != item["sha256"] or item["image"]["donor"] != item["donor"]:
        raise Refused("received section no longer matches its custody record")
    return item


def _align(store, req):
    fields(req, ["op", "root", "asset", "port", "carry", "generators"])
    root = nat(req["root"])
    asset = _asset(store, req["asset"])
    image = asset["image"]
    old = _check_image(image, asset["donor"])
    port = clock_section._port(store, req["port"])
    spec = port["source"]["after"]
    _, _, new = clock_port._view(store, spec)
    carry = [new.point(x) for x in sequence(req["carry"], "receiver's physical position map")]
    generators = sequence(req["generators"], "receiver's clock-word interpretation")
    cmp = comparison(old, new, carry, generators)
    if new.classes != port["new_classes"] or cmp["class_failure"] is not None or cmp["observable_square"] is not None:
        raise Refused("receiver's physical identification does not respect both rooted clocks")

    proofs, assigned = {}, {}
    for token, proof in image["proofs"].items():
        hops = [*_hops(proof), [store.world, root]]
        mapped = dict(proof, route=[r for _, r in hops], hops=hops)
        address = digest(mapped)
        if address in proofs and proofs[address] != mapped:
            raise Refused("two transferred histories have the same proof address")
        proofs[address] = mapped
        assigned[token] = address
    targets = sorted(proofs)
    indices = {t: i for i, t in enumerate(targets)}
    rows = sorted({(carry[x], bit, indices[assigned[t]]) for x, bit, t in image["rows"]})
    classes = section_join.collect(new.classes, [True] * new.size, "all", len(targets), rows)
    for c in classes:
        for row in c["rows"]:
            row[2] = targets[row[2]]
    report = {"view": clock_section._view_key(store, spec), "classes": classes, "proofs": proofs,
              "asset": asset["root"], "asset_sha256": asset["sha256"], "port": port["root"], "port_sha256": digest(port),
              "carry": carry, "generators": generators, "comparison": cmp}
    item = {"kind": ALIGNMENT, "world": store.world, "root": root, "report": report, "sha256": digest(report)}
    with store.transaction():
        observation_arena._current(store, port["owner"])
        environment_witness.insert(store, item)
    return {"world": store.world, "root": root, "donor": asset["donor"], "view": report["view"], "sha256": item["sha256"]}


def historical(store, root):
    """Reopen this receiver's immutable alignment without contacting the donor."""
    item = observation_arena.at_root(store, store.world, nat(root), ALIGNMENT)
    report = item["report"]
    if (digest(report) != item["sha256"] or _asset(store, report["asset"])["sha256"] != report["asset_sha256"]
            or digest(clock_section._port(store, report["port"])) != report["port_sha256"]):
        raise Refused("the historical section differs from its recorded receiving alignment")
    return dict(report, world=store.world, root=root)


def handle(store, req):
    operations = {
        "export-clock-section": _export,
        "install-clock-section": _install,
        "align-clock-section": _align,
    }
    return operations[req["op"]](store, req)
