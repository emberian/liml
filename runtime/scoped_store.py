"""Durable custody of a replayable lexical operation session."""

from calculus.notation import fields, nat, sequence
from . import json_words, scoped_checkpoint, scoped_ground_origins, scoped_lineage
from .capsule_store import digest, first_event, packed
from .language import decimal_integer, decimal_text
from .vat import Refused


SCHEMA = """
CREATE TABLE IF NOT EXISTS scoped_transitions (
    branch TEXT NOT NULL, ticket TEXT NOT NULL, command TEXT NOT NULL, response TEXT NOT NULL,
    PRIMARY KEY(branch, ticket)
);
CREATE TABLE IF NOT EXISTS scoped_imports (
    world TEXT NOT NULL, root TEXT NOT NULL, archive TEXT NOT NULL, PRIMARY KEY(world, root)
);
CREATE TABLE IF NOT EXISTS scoped_observation_roots (
    branch TEXT NOT NULL, ticket_digest TEXT NOT NULL, root TEXT NOT NULL, publication_digest TEXT NOT NULL,
    PRIMARY KEY(branch, ticket_digest, root)
);
"""


def policies(req):
    selected = {}
    for name in ("live_policy", "replay_policy"):
        scoped_checkpoint.validate_policy(req[name])
        selected[name] = req[name]
    return selected


def pin(archive):
    return {k: nat(archive[k]) for k in ("world", "branch", "root")}


def ticket(store, branch, state):
    result = {"format": "scoped-ticket/1", "world": store.world, "branch": decimal_integer(branch),
              "revision": len(state["image"]["turns"]), "epoch": state["epoch"],
              "origin": state["origin"], "image": digest(state["image"]),
              "authority": digest([state["replay_policy"], state["live_policy"]])}
    if state.get("ground_payments"):
        result["ground_payments"] = digest(state["ground_payments"])
    if state.get("lineage"):
        result["lineage"] = digest(state["lineage"])
    return result


def observation(store, branch, state):
    image = state["image"]
    result = image["turns"][-1] if image["turns"] else image["boot"]
    current = ticket(store, branch, state)
    out = {**result, "ticket": current, "revision": current["revision"], "duplicate": False}
    if "local_grant_receipt" in state:
        out["local_grant_receipt"] = state["local_grant_receipt"]
    return out


def prior_registration(store, branch, registration):
    earlier = first_event(store, branch)
    if earlier is None:
        return None
    if earlier.get("registration") != registration:
        raise Refused("branch has a different scoped registration")
    if store.state(branch)["epoch"] != 0:
        raise Refused("registration predates the current scoped authority")
    return dict(earlier["result"], duplicate=True)


def register(store, branch, registration, image, origin, selected, lineage=(), local_receipt=None, warrant_ancestors=()):
    state = {"kind": "scoped", "image": image, "origin": origin, "epoch": 0, **selected}
    if lineage:
        state["lineage"] = lineage
    if warrant_ancestors:
        state["warrant_ancestors"] = warrant_ancestors
    if local_receipt is not None:
        state["local_grant_receipt"] = local_receipt
    store.new_branch(branch, state)
    result = observation(store, branch, state)
    store.event(branch, op=registration["op"], registration=registration, result=result)
    return result


def warrant_book(store, branch, state, *, payments=()):
    """Recover dependencies for prior answers and the pending paid cut only."""
    if not payments and not any("family_origins" in t for t in state["image"]["turns"]):
        return (), None
    from . import scoped_warrant_book
    records = scoped_warrant_book.book(store, branch, state)
    refs = scoped_warrant_book.live_refs(records, store, branch, state, payments) if payments else []
    return records, refs or None


def start(store, branch, req):
    fields(req, ["op", "branch", "source", "live_policy", "replay_policy"])
    selected = policies(req)
    registration = {"op": req["op"], "source": digest(req["source"]), "policy": digest(selected)}
    old = prior_registration(store, branch, registration)
    if old is not None:
        return old
    image, _, live_policy, receipt = scoped_checkpoint.start_turn(store.kernel, req["source"], selected["live_policy"])
    selected["live_policy"] = live_policy
    return register(store, branch, registration, image, None, selected, local_receipt=receipt)


def seal(store, branch, state, root):
    key = decimal_text(nat(root))
    local_branch = decimal_integer(branch)
    previous = store.one("SELECT content FROM roots WHERE id=?", key)
    if previous is not None:
        if previous["kind"] == "scoped" and previous["archive"]["branch"] == local_branch:
            return previous["archive"]
        raise Refused("immutable root has different contents")
    archive = {"format": "scoped-seal/1", "world": store.world, "branch": local_branch, "root": root,
               "revision": len(state["image"]["turns"]), "image": state["image"], "parent": state["origin"]}
    if state.get("lineage"):
        archive["lineage"] = state["lineage"]
    origins = scoped_ground_origins.export(store, branch, state, root)
    if origins:
        archive["ground_origins"] = origins
    if state.get("lineage") and any("family_origins" in t for t in state["image"]["turns"]):
        from . import scoped_warrant_book
        ancestors = scoped_warrant_book.fork_ancestors(store, branch, state)
        if ancestors:
            archive["warrant_ancestors"] = ancestors
    observations = [[decimal_integer(r), h] for r, h in store.db.execute(
        "SELECT root,publication_digest FROM scoped_observation_roots WHERE branch=? AND ticket_digest=? ORDER BY root",
        (branch, digest(ticket(store, branch, state))))]
    if observations:
        archive["observations"] = observations
    store.db.execute("INSERT INTO roots VALUES (?,?)", (key, packed({"kind": "scoped", "archive": archive})))
    store.event(branch, op="seal-scoped", root=root, revision=archive["revision"])
    return archive


def check_parent(store, archive):
    parent = archive["parent"]
    if parent is None:
        return
    fields(parent, ["world", "branch", "root"])
    parent = pin(parent)
    if parent["world"] == archive["world"]:
        raise Refused("scoped handoff must change custody")
    root_key = decimal_text(parent["root"])
    if parent["world"] == store.world:
        publication = store.one("SELECT content FROM roots WHERE id=?", root_key)
        if publication is None or publication.get("kind") != "scoped":
            raise Refused("scoped lineage has no corresponding local seal")
        previous = publication["archive"]
    else:
        previous = store.one("SELECT archive FROM scoped_imports WHERE world=? AND root=?",
                             decimal_text(parent["world"]), root_key)
        if previous is None:
            return
    image = archive["image"]
    prefix = dict(image, turns=image["turns"][:previous["revision"]])
    if (pin(previous) != parent or packed(previous["image"]) != packed(prefix)
            or packed(previous.get("lineage", [])) != packed(archive.get("lineage", []))):
        raise Refused("scoped image differs from the known parent history")


def install(store, branch, req):
    fields(req, ["op", "branch", "archive", "live_policy", "replay_policy"])
    selected = policies(req)
    archive = fields(req["archive"], ["format", "world", "branch", "root", "revision", "image", "parent"],
                     ["lineage", "ground_origins", "warrant_ancestors", "observations"])
    origin = pin(archive)
    if archive["format"] != "scoped-seal/1" or origin["world"] == store.world:
        raise Refused("expected a scoped seal from another custodian")
    seen_observations = set()
    for reference in sequence(archive.get("observations", []), "observation references"):
        publication, checksum = sequence(reference, "sealed observation", 2)
        scoped_lineage._hash(checksum)
        if nat(publication) == origin["root"] or publication in seen_observations:
            raise Refused("conflicting immutable observation root in scoped seal")
        seen_observations.add(publication)
    image = archive["image"]
    if (not isinstance(image, dict) or not isinstance(image.get("turns"), list)
            or nat(archive["revision"]) != len(image["turns"])):
        raise Refused("scoped seal revision differs from the captured history")
    registration = {"op": req["op"], "archive": digest(archive), "policy": digest(selected)}
    old = prior_registration(store, branch, registration)
    if old is not None:
        return old
    key = (decimal_text(origin["world"]), decimal_text(origin["root"]))
    stored = store.db.execute("SELECT archive FROM scoped_imports WHERE world=? AND root=?", key).fetchone()
    encoded = packed(archive)
    if stored is not None and stored[0] != encoded:
        raise Refused("scoped source pin has a different publication")
    check_parent(store, archive)
    # Each occupant pays its own replay policy, including on an existing pin.
    lineage = archive.get("lineage", [])
    traces = ()
    if "warrant_ancestors" in archive or any("family_origins" in t for t in image["turns"]):
        from . import scoped_warrant_book
        traces = scoped_warrant_book.archive_book(store, archive)
    else:
        scoped_ground_origins.validate(archive, store)
    scoped_lineage.verify(store, image, lineage, selected["replay_policy"], archive=archive, trace_book=traces)
    if stored is None:
        store.db.execute("INSERT INTO scoped_imports VALUES (?,?,?)", (*key, encoded))
    return register(store, branch, registration, image, origin, selected, lineage,
                    warrant_ancestors=archive.get("warrant_ancestors", ()))


def fork_cut(store, parent, child, supplied, registration):
    state = store.state(parent)
    if (state.get("kind") != "scoped" or not isinstance(supplied, dict)
            or packed([supplied.get("world"), supplied.get("branch")]) != packed([store.world, decimal_integer(parent)])):
        raise Refused("fork requires a ticket from its scoped parent")
    existing = prior_registration(store, child, registration)
    if existing is not None:
        if state["epoch"] != supplied.get("epoch"):
            raise Refused("fork ticket predates the current parent authority")
    elif packed(supplied) != packed(ticket(store, parent, state)):
        raise Refused("stale or foreign scoped parent ticket")
    return state, existing


def fork_client(store, req):
    fields(req, ["op", "branch", "ticket", "child", "program", "replay_policy", "live_policy"])
    parent, child = decimal_text(nat(req["branch"])), decimal_text(nat(req["child"]))
    if parent == child:
        raise Refused("a scoped fork needs a new child branch")
    selected = policies(req)
    supplied = req["ticket"]
    registration = {"op": req["op"], "parent": digest(supplied),
                    "program": digest(req["program"]), "policy": digest(selected)}
    with store.transaction(read=True):
        state, previous = fork_cut(store, parent, child, supplied, registration)
        if previous is not None:
            return previous
        traces, _ = warrant_book(store, parent, state)
    # The owner admits the saved parent, and the child admits the edited
    # program at that same observable prefix. Neither publishes a live turn.
    if packed(state["replay_policy"]) != packed(selected["replay_policy"]):
        scoped_checkpoint.verify(store.kernel, state["image"], state["replay_policy"], trace_book=traces)
    image = scoped_checkpoint.edit_client(store.kernel, state["image"], req["program"], selected["replay_policy"],
                                          trace_book=traces)
    edit = scoped_lineage.entry(supplied, req["child"], state["image"]["source"]["client"]["program"],
                                image["source"]["client"]["program"])
    with store.transaction():
        current, previous = fork_cut(store, parent, child, supplied, registration)
        if previous is not None:
            return previous
        lineage = [*current.get("lineage", []), edit]
        result = register(store, child, registration, image, None, selected, lineage,
                          warrant_ancestors=current.get("warrant_ancestors", ()))
        store.event(parent, op=req["op"], child=req["child"], cut=supplied, created=result["ticket"])
        return result


def consumed(store, branch, state, received, command):
    """Look up this exact attempt or check its precondition at this cut."""
    if state.get("kind") != "scoped":
        raise Refused("ticket requires a scoped session")
    recorded = store.db.execute("SELECT command,response FROM scoped_transitions WHERE branch=? AND ticket=?",
                                (branch, received)).fetchone()
    if recorded is not None:
        if recorded[0] != command:
            raise Refused("scoped ticket already committed a different command")
        result = json_words.loads(recorded[1])
        if result["ticket"]["epoch"] != state["epoch"]:
            raise Refused("scoped ticket predates the current authority")
        return dict(result, duplicate=True)
    if received != packed(ticket(store, branch, state)):
        raise Refused("stale or foreign scoped ticket")
    return None


def commit(store, branch, state, req, received, command):
    result = observation(store, branch, state)
    store.save(branch, state)
    store.db.execute("INSERT INTO scoped_transitions VALUES (?,?,?,?)", (branch, received, command, packed(result)))
    store.event(branch, op=req["op"], consumed=req["ticket"], result=result)
    return result


def step(store, req):
    fields(req, ["op", "branch", "ticket"], ["edition"])
    branch = decimal_text(nat(req["branch"]))
    edition = req.get("edition")
    command = packed({"op": req["op"]} if edition is None else {"op": req["op"], "edition": edition})
    received = packed(req["ticket"])
    with store.transaction(read=True):
        original = store.state(branch)
        prior = consumed(store, branch, original, received, command)
        if prior is not None:
            return prior
        paid = original.get("ground_payments", []) if edition is None else []
        traces, origins = warrant_book(store, branch, original, payments=paid)

    # Native replay may take time. Another member may revoke a grant, or
    # win the same turn, while this side-effect-free computation is running.
    # Only retrying this exact parked family may use its locally checked payments.
    # An explicit edition change introduces a new judgment, even for a repeated triple.
    image, _, live_policy, receipt = scoped_checkpoint.advance_turn(
        store.kernel, original["image"], original["replay_policy"], original["live_policy"],
        edition=edition, cut_grounds=paid, trace_book=traces, origins=origins)
    with store.transaction():
        current = store.state(branch)
        prior = consumed(store, branch, current, received, command)
        if prior is not None:
            return prior
        current.pop("ground_payments", None)
        current.update(image=image, live_policy=live_policy)
        if receipt is not None:
            current["local_grant_receipt"] = receipt
        else:
            current.pop("local_grant_receipt", None)
        return commit(store, branch, current, req, received, command)


def change_authority(store, branch, state, req):
    fields(req, ["op", "branch", "ticket", "live_policy", "replay_policy"])
    selected = policies(req)
    received, command = packed(req["ticket"]), packed({"op": req["op"], **selected})
    prior = consumed(store, branch, state, received, command)
    if prior is not None:
        return prior
    state.pop("local_grant_receipt", None)
    state.pop("ground_payments", None)
    state.update(selected, epoch=state["epoch"] + 1)
    return commit(store, branch, state, req, received, command)


def handle(store, branch, state, req):
    op = req["op"]
    if op == "set-scoped-authority":
        return change_authority(store, branch, state, req)
    if op == "seal-scoped":
        fields(req, ["op", "branch", "root"])
        return seal(store, branch, state, req["root"])
    if op in ("inspect-scoped", "reopen-scoped"):
        fields(req, ["op", "branch"], ["residual"] if op == "reopen-scoped" else [])
        if type(req.get("residual", False)) is not bool:
            raise Refused("residual must be a Boolean")
        if op == "reopen-scoped":
            traces, _ = warrant_book(store, branch, state)
            scoped_lineage.verify(store, state["image"], state.get("lineage", []), state["replay_policy"],
                                  trace_book=traces)
        head = observation(store, branch, state)
        if req.get("residual"):
            from .scoped_family import current_grounds
            head["residual"] = None
            if head["status"] == "family-wait":
                cut = [*state["live_policy"].get("grounds", []), *state.get("ground_payments", [])]
                required, missing = current_grounds(store.kernel, head["event"]["claims"], cut)
                head["residual"] = {"required": list(map(list, required)), "missing": list(map(list, missing))}
        return head
    raise Refused("unknown scoped session operation")
