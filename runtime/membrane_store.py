"""Durable branching and resumption of a resident's editable upstream reads."""
from calculus.notation import fields, nat, sequence
from . import membrane_channels as channels, membrane_feed, membrane_program as source, membrane_readout as readout
from .capsule_store import packed
from .language import decimal_integer, decimal_text

SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_imports (
  world TEXT NOT NULL, root TEXT NOT NULL, content TEXT NOT NULL, PRIMARY KEY(world,root)
);
CREATE TABLE IF NOT EXISTS membrane_edits (
  branch TEXT NOT NULL, revision TEXT NOT NULL, intent TEXT NOT NULL, receipt TEXT NOT NULL,
  PRIMARY KEY(branch,revision)
);
""" + membrane_feed.SCHEMA


def local_root(store, root):
    return store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))


def imported_image(store, world, root):
    return store.one("SELECT content FROM membrane_imports WHERE world=? AND root=?",
                     decimal_text(nat(world)), decimal_text(nat(root)))


def remember(store, world, root, content):
    old = imported_image(store, world, root)
    if old is None:
        store.db.execute("INSERT INTO membrane_imports VALUES (?,?,?)",
                         (decimal_text(world), decimal_text(root), packed(content)))
    elif packed(old) != packed(content):
        raise ValueError("membrane publication conflicts with its pinned contents")


def check_original(store, original):
    fields(original, ["kind", "source", "program", "bindings"])
    pin = fields(original["source"], ["world", "branch", "root"])
    for key in pin:
        nat(pin[key])
    if original["kind"] != "membrane-source":
        raise ValueError("expected an authored membrane publication")
    source.validate_program(original["program"])
    for binding in sequence(original["bindings"], "published membrane bindings", len(original["program"]) - 1):
        source.validate_binding(binding)
    if pin["world"] == store.world:
        prior = local_root(store, pin["root"])
    else:
        prior = imported_image(store, pin["world"], pin["root"])
    if (prior is not None or pin["world"] == store.world) and packed(prior) != packed(original):
        raise ValueError("membrane differs from its authored source pin")


def verify_image(store, image):
    fields(image, ["kind", "world", "branch", "root", "source", "original", "program", "bindings", "reads", "revision"])
    for k in ("world", "branch", "root", "revision"):
        nat(image[k])
    if image["world"] == store.world and packed(local_root(store, image["root"])) != packed(image):
        raise ValueError("membrane image differs from its local sealed publication")
    original = image["original"]
    check_original(store, original)
    if (image["kind"] != "membrane" or packed(image["program"]) != packed(original["program"])
            or packed(image["source"]) != packed(original["source"])):
        raise ValueError("membrane fork substituted a different source telescope")
    view = readout.evaluate(store, image["program"], image["bindings"], image["reads"])
    for i, (binding, reading) in enumerate(zip(image["bindings"], image["reads"])):
        if "frozen" in binding and packed(binding) != packed(original["bindings"][i]):
            raise ValueError("frozen statement differs from this binder's authored citation")
        if reading and reading["subject"] != view["subjects"][i]:
            raise ValueError("archived channel address disagrees with its reconstructed prefix")
    return view


def rendered(store, branch, state):
    return dict(state["view"], world=store.world, branch=decimal_integer(branch), revision=state["revision"])


def refresh(store, branch, state, *, changed_index=None):
    before = state.get("view")
    view = readout.evaluate(store, state["original"]["program"], state["bindings"], state["reads"],
                            previous=before, changed_index=changed_index)
    for i, subject in enumerate(view["subjects"]):
        reading, route = state["reads"][i], state["routes"][i]
        if reading is not None and reading["subject"] != subject:
            state["reads"][i] = None
        if route is not None and route["subject"] != subject:
            state["routes"][i] = None
    state["view"] = view
    return rendered(store, branch, state)


def install(store, branch, item, registration):
    if item["kind"] == "membrane-source":
        original = item
        check_original(store, original)
        bindings, reads = original["bindings"], [None] * len(original["bindings"])
        view = readout.evaluate(store, original["program"], bindings, reads)
    else:
        view = verify_image(store, item)
        original, bindings, reads = item["original"], item["bindings"], item["reads"]
        if item["world"] != store.world:
            remember(store, item["world"], item["root"], item)
    pin = original["source"]
    if pin["world"] != store.world:
        remember(store, pin["world"], pin["root"], original)
    previous = store.one("SELECT state FROM branches WHERE id=?", branch)
    if previous is not None:
        if previous.get("kind") != "membrane" or previous["registration"] != registration:
            raise ValueError("branch id already binds a different membrane")
        return dict(rendered(store, branch, previous), duplicate=True)
    state = dict(kind="membrane", original=original, bindings=bindings, reads=reads, view=view,
                 routes=[None] * len(reads), next_slot=0, revision=0, registration=registration)
    result = rendered(store, branch, state)
    store.new_branch(branch, state)
    store.event(branch, op="open-membrane", registration=registration, source=pin)
    return dict(result, duplicate=False)


def archive(store, branch, state, root):
    original = state["original"]
    image = dict(kind="membrane", world=store.world, branch=decimal_integer(branch), root=nat(root),
                 source=original["source"], original=original, program=original["program"],
                 bindings=state["bindings"], reads=state["reads"], revision=state["revision"])
    old = local_root(store, root)
    if old is not None:
        if old.get("kind") != "membrane" or old.get("branch") != image["branch"]:
            raise ValueError("membrane root already publishes a different object")
        return old
    store.db.execute("INSERT INTO roots VALUES (?,?)", (decimal_text(root), packed(image)))
    store.event(branch, op="seal-membrane", root=root, revision=state["revision"])
    return image


def fresh(state):
    result = state["next_slot"]
    state["next_slot"] += 1
    return result


def at(state, number):
    index = nat(number)
    if index >= len(state["bindings"]):
        raise ValueError("membrane binder index out of range")
    return index


def edit(store, branch, state, req):
    fields(req, ["op", "branch", "revision", "index", "binding"])
    revision, i = nat(req["revision"]), at(state, req["index"])
    if revision != state["revision"]:
        # A client may have lost its original acknowledgement before more channel turns arrived.
        previous = store.one("SELECT receipt FROM membrane_edits WHERE branch=? AND revision=? AND intent=?",
                             branch, decimal_text(revision), packed(req))
        if previous is not None:
            return dict(previous, duplicate=True)
        raise ValueError("membrane edit addresses a different revision")
    new = req["binding"]
    if packed(new) == packed({"freeze": True}):
        reading = state["reads"][i]
        if reading is None or state["view"]["observations"][i] is None:
            raise ValueError("freezing requires the current admitted channel observation")
        new = {"held": reading}
    elif packed(new) == packed({"original": True}):
        new = state["original"]["bindings"][i]
    elif not isinstance(new, dict) or set(new) not in ({"live"}, {"hole"}):
        raise ValueError("edit requires live, hole, freeze, or original binding")
    else:
        source.validate_binding(new)
    if packed(new) == packed(state["bindings"][i]):
        return dict(rendered(store, branch, state), duplicate=True)
    state["bindings"][i], state["reads"][i], state["routes"][i] = new, None, None
    before = state["view"]
    state["revision"] += 1
    result = refresh(store, branch, state, changed_index=i)
    store.save(branch, state)
    store.db.execute("INSERT INTO membrane_edits VALUES (?,?,?,?)",
                     (branch, decimal_text(revision), packed(req), packed(result)))
    membrane_feed.append(store, branch, state["revision"], i, "edit", before, result)
    store.event(branch, op="edit-membrane", revision=revision, index=i, binding=new)
    return result


def route_request(store, branch, state, i):
    subject, binding = state["view"]["subjects"][i], state["bindings"][i]
    if subject is None or "live" not in binding:
        raise ValueError("binder has no current live upstream address")
    route = state["routes"][i]
    if route is None:
        question = dict(caller=store.world, branch=decimal_integer(branch), slot=fresh(state),
                        **binding["live"], method=subject[2], arg=subject[3])
        route = dict(subject=subject, question=question, ticket=None)
        state["routes"][i] = route
    if route["ticket"] is None:
        route["ticket"] = fresh(state)
    last = state["reads"][i]
    after = last["offer"]["generation"] if last else 0
    request = dict(op="read-channel", question=route["question"], after=after, ticket=route["ticket"])
    if last and last["offer"]["question"] != route["question"]:
        request["predecessor"] = last["offer"]
    store.save(branch, state)
    return request


def deliver(store, branch, state, i, offer):
    route = state["routes"][i]
    previous = state["reads"][i]
    if previous and packed(offer) == packed(previous["offer"]):
        return dict(rendered(store, branch, state), duplicate=True)
    if (route is None or route["ticket"] is None or packed(offer.get("question")) != packed(route["question"])
            or packed(offer.get("ticket")) != packed(route["ticket"])):
        raise ValueError("delayed delivery addresses a previous membrane binding")
    after = previous["offer"]["generation"] if previous else 0
    if offer.get("status") == "caught-up":
        if offer.get("generation") != after or offer.get("root") is not None or offer.get("row") is not None:
            raise ValueError("channel cursor differs from current subscription")
        return dict(rendered(store, branch, state), caught_up=True)
    channels.verify_offer(store, offer)
    if offer["generation"] != after + 1:
        raise ValueError("channel update does not follow its consumed predecessor")
    state["reads"][i] = dict(subject=route["subject"], offer=offer)
    route["ticket"] = None
    before = state["view"]
    state["revision"] += 1
    result = refresh(store, branch, state, changed_index=i)
    store.save(branch, state)
    kind = "observe" if offer["status"] == "present" else "withdraw"
    membrane_feed.append(store, branch, state["revision"], i, kind, before, result)
    store.event(branch, op="membrane-channel", index=i, revision=state["revision"], offer=offer)
    return result


def handle(store, branch, state, req):
    op = req["op"]
    if op == "membrane-events":
        return membrane_feed.page(store, branch, state, req)
    if op in ("membrane-view", "tick", "output"):
        return rendered(store, branch, state)
    if op == "edit-membrane":
        return edit(store, branch, state, req)
    if op == "membrane-question":
        return route_request(store, branch, state, at(state, req["index"]))
    if op == "deliver-membrane":
        return deliver(store, branch, state, at(state, req["index"]), req["offer"])
    if op == "seal-membrane":
        return archive(store, branch, state, req["root"])
    if op == "fork":
        source_root, child = nat(req["root"]), decimal_text(nat(req["child"]))
        image = archive(store, branch, state, source_root)
        return install(store, child, image, {"world": store.world, "root": source_root})
    raise ValueError("unknown membrane resident operation")
