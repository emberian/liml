"""Persist typed conversion functions with the script publications that supplied their frames."""
from calculus.conversion_functions import (application_backend, apply_package, form_package,
                                          link_checkpoint, package_type, package_words)
from calculus.function_codec import read_package
from calculus.notation import fields, nat, sequence
from calculus.script import phase_word
from . import json_words, script_store
from .capsule_store import digest, packed
from .conversion_store import previous
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS function_imports (
  world TEXT NOT NULL, root TEXT NOT NULL, archive TEXT NOT NULL, package TEXT NOT NULL,
  PRIMARY KEY(world,root)
);
"""


def local_script(store, branch, root):
    branch_key = decimal_text(nat(branch))
    state = store.state(branch_key)
    if state.get("kind") != "script":
        raise ValueError("frame references require a script branch")
    return script_store.seal(store, branch_key, state, nat(root))


def frame_at(archive, phase):
    index = phase_word(phase)
    history = archive["checkpoint"]["history"]
    if index >= script_store.live_length(archive):
        raise ValueError("captured phase is absent from its source script")
    return history[index]


def sources_by_pin(sources):
    by_pin = {}
    for archive in sources:
        key = nat(archive["world"]), nat(archive["root"])
        known = by_pin.setdefault(key, archive)
        if known is not archive and packed(known) != packed(archive):
            raise ValueError("conflicting publications at one captured script pin")
    return by_pin


def register(store, branch, descriptor, package, recipe, sources, status, *, backend=None):
    store.new_branch(branch, dict(kind="function", package=package, recipe=recipe, sources=sources))
    result = dict(op=descriptor["op"], status=status, type=package_type(package), duplicate=False)
    if backend is not None:
        result["application_backend"] = backend
    store.event(branch, op=descriptor["op"], registration=descriptor, result=result)
    return result


def start(store, branch, req):
    fields(req, ["op", "branch", "expression"], ["captures"])
    captures = sequence(req.get("captures", []), "captures")
    descriptor = dict(op=req["op"], expression=digest(req["expression"]), captures=captures)
    old = previous(store, branch, descriptor)
    if old is not None:
        return old
    frames, archives, refs = [], [], []
    for capture in captures:
        fields(capture, ["branch", "root", "phase"])
        archive = local_script(store, capture["branch"], capture["root"])
        frames.append(frame_at(archive, capture["phase"]))
        refs.append([archive["world"], archive["root"], capture["phase"]])
        archives.append(archive)
    package = form_package(req["expression"], frames)
    recipe = dict(form=req["expression"], captures=refs)
    return register(store, branch, descriptor, package, recipe, list(sources_by_pin(archives).values()), "formed")


def apply(store, branch, function, req):
    fields(req, ["op", "branch", "argument", "child"], ["backend", "fuel"])
    child = decimal_text(nat(req["child"]))
    descriptor = dict(op=req["op"], function=decimal_integer(branch), argument=nat(req["argument"]))
    requested = req.get("backend", "auto")
    if requested != "auto":
        descriptor["backend"] = requested
    if "fuel" in req:
        descriptor["fuel"] = nat(req["fuel"])
    old = previous(store, child, descriptor)
    if old is not None:
        return old
    argument = store.state(decimal_text(req["argument"]))
    if argument.get("kind") != "function":
        raise ValueError("application requires a conversion-function value as its argument")
    backend = application_backend(requested)
    package = apply_package(function["package"], argument["package"], descriptor.get("fuel"), backend=backend)
    recipe = {"apply": [function["recipe"], argument["recipe"]]}
    sources = sources_by_pin([*function["sources"], *argument["sources"]])
    return register(store, child, descriptor, package, recipe, list(sources.values()), "applied", backend=backend)


def proof(state):
    return dict(recipe=state["recipe"], sources=state["sources"], words=package_words(state["package"]))


def replay(store, image):
    fields(image, ["recipe", "sources", "words"])
    sources = sequence(image["sources"], "function sources")
    by_pin = sources_by_pin(sources)
    used = set()

    def evaluate(recipe):
        if isinstance(recipe, dict) and "apply" in recipe:
            fields(recipe, ["apply"])
            left, right = sequence(recipe["apply"], "application", 2)
            return apply_package(evaluate(left), evaluate(right))
        fields(recipe, ["form", "captures"])
        frames = []
        for ref in sequence(recipe["captures"], "captured references"):
            world, root, phase = sequence(ref, "captured reference", 3)
            key = nat(world), nat(root)
            if key not in by_pin:
                raise ValueError("no script publication for captured frame")
            if key not in used:
                script_store.admit_archive(store, by_pin[key])
                used.add(key)
            frames.append(frame_at(by_pin[key], phase))
        return form_package(recipe["form"], frames)

    package = read_package(image["words"])
    expected = evaluate(image["recipe"])
    if len(used) != len(sources):
        raise ValueError("function archive has unused or duplicate script publications")
    if package != expected:
        raise ValueError("function value differs from its replayed lexical closure")
    return package


def seal(store, branch, state, root):
    root_key = decimal_text(nat(root))
    branch_id = decimal_integer(branch)
    published = store.one("SELECT content FROM roots WHERE id=?", root_key)
    if published is not None:
        if published["kind"] == "function" and published["archive"]["branch"] == branch_id:
            return published["archive"]
        raise ValueError("immutable root already has different contents")
    archive = dict(world=store.world, root=root, branch=branch_id, closure=proof(state))
    store.db.execute("INSERT INTO roots VALUES (?,?)", (root_key, packed(dict(kind="function", archive=archive))))
    store.event(branch, op="seal-function", root=root)
    return archive


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"])
    archive = fields(req["archive"], ["world", "branch", "root", "closure"])
    origin = {k: nat(archive[k]) for k in ("world", "root", "branch")}
    if origin["world"] == store.world:
        raise ValueError("function handoff requires another custodian")
    descriptor = dict(op=req["op"], origin=origin, archive=digest(archive))
    old = previous(store, branch, descriptor)
    if old is not None:
        return old
    encoded = packed(archive)
    address = script_store.import_address(origin)
    saved = store.db.execute("SELECT archive,package FROM function_imports WHERE world=? AND root=?", address).fetchone()
    image = archive["closure"]
    if saved is None:
        package = replay(store, image)
        store.db.execute("INSERT INTO function_imports VALUES (?,?,?,?)", (*address, encoded, packed(package)))
    else:
        if saved[0] != encoded:
            raise ValueError("a different function occupies the source pin")
        package = json_words.loads(saved[1])
    return register(store, branch, descriptor, package, image["recipe"], image["sources"], "installed")


def linked(package, live):
    program = {"function": digest(package_words(package))}
    history = live["checkpoint"]["history"][:script_store.live_length(live)]
    checkpoint = link_checkpoint(package, history)
    return program, live["request"], checkpoint


def replay_genesis(store, genesis):
    fields(genesis, ["closure", "live"])
    package = replay(store, genesis["closure"])
    script_store.admit_archive(store, genesis["live"])
    return linked(package, genesis["live"])


def instantiate(store, branch, state, req):
    fields(req, ["op", "branch", "child", "live"])
    child = decimal_text(nat(req["child"]))
    pin = fields(req["live"], ["branch", "root"])
    descriptor = dict(op=req["op"], function=decimal_integer(branch),
                      live={key: nat(pin[key]) for key in ("branch", "root")})
    old = previous(store, child, descriptor)
    if old is not None:
        return old
    live = local_script(store, pin["branch"], pin["root"])
    program, request, checkpoint = linked(state["package"], live)
    genesis = dict(closure=proof(state), live=live)
    return script_store.register(store, child, descriptor, program, request, checkpoint, None, genesis=genesis)


def handle(store, branch, state, req):
    op = req["op"]
    if op == "output":
        return state["package"]
    if op == "apply-function":
        return apply(store, branch, state, req)
    if op == "instantiate-function":
        return instantiate(store, branch, state, req)
    if op == "seal-function":
        fields(req, ["op", "branch", "root"])
        return seal(store, branch, state, req["root"])
    raise ValueError("unknown conversion-function operation")
