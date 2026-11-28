"""Reconstruct the local revision feed of a membrane born before feed indexing."""

from calculus.notation import nat
from . import json_words, membrane_feed, membrane_program, membrane_readout, membrane_store
from .capsule_store import packed
from .language import decimal_integer


def _at_birth(store, live, event):
    registration = live["registration"]
    if packed(event["registration"]) != packed(registration):
        raise ValueError("membrane opening differs from its registered pin")
    world, root = nat(registration["world"]), nat(registration["root"])
    item = (membrane_store.local_root(store, root) if world == store.world else
            membrane_store.imported_image(store, world, root))
    if item is None:
        raise ValueError("membrane feed has no immutable opening checkpoint")
    if item["kind"] == "membrane-source":
        original = item
        membrane_store.check_original(store, original)
        pin = original["source"]
        bindings = list(original["bindings"])
        reads = [None] * len(bindings)
        view = membrane_readout.evaluate(store, original["program"], bindings, reads)
    else:
        view = membrane_store.verify_image(store, item)
        original, pin = item["original"], item
        bindings, reads = list(item["bindings"]), list(item["reads"])
    if ((pin["world"], pin["root"]) != (world, root) or packed(original) != packed(live["original"])
            or packed(event["source"]) != packed(original["source"])):
        raise ValueError("membrane feed opening differs from its original publication")
    # The received image can carry nonzero channel generations. This branch
    # acquired its own revision counter when it opened that immutable image.
    return dict(original=original, bindings=bindings, reads=reads,
                routes=[None] * len(reads), revision=0, view=view)


def _edit(state, index, event):
    if nat(event["revision"]) != state["revision"]:
        raise ValueError("membrane edit has a noncontiguous source revision")
    binding = event["binding"]
    if packed(binding) == packed(state["bindings"][index]):
        raise ValueError("unchanged membrane binding recorded as an edit")
    if isinstance(binding, dict) and set(binding) == {"held"}:
        if (state["view"]["observations"][index] is None or
                packed(binding["held"]) != packed(state["reads"][index])):
            raise ValueError("membrane freeze differs from its admitted observation")
    else:
        membrane_program.validate_binding(binding)
        if "frozen" in binding and packed(binding) != packed(state["original"]["bindings"][index]):
            raise ValueError("membrane edit substituted a historical citation")
    state["bindings"][index], state["reads"][index] = binding, None
    return "edit"


def _observation(store, branch, state, index, event):
    if nat(event["revision"]) != state["revision"] + 1:
        raise ValueError("membrane delivery has a noncontiguous destination revision")
    subject = state["view"]["subjects"][index]
    route = state["bindings"][index].get("live")
    if subject is None or route is None:
        raise ValueError("membrane delivery has no reachable live question")
    offer = event["offer"]
    q = offer["question"]
    previous = state["reads"][index]
    after = previous["offer"]["generation"] if previous is not None else 0
    if ((q["caller"], q["branch"], q["world"], q["channel"], q["method"], q["arg"]) !=
            (store.world, decimal_integer(branch), route["world"], route["channel"], *subject[2:])
            or nat(offer["generation"]) != after + 1):
        raise ValueError("membrane delivery differs from its reachable subscription or generation")
    # refresh checks the issued offer, reconstructs downstream subjects, and
    # clears obsolete receipts just as it did when this turn originally ran.
    state["reads"][index] = dict(subject=subject, offer=offer)
    return "observe" if offer["status"] == "present" else "withdraw"


def rebuild(store, branch, live):
    """Fill missing rows in the calling write transaction, verifying any rows already present."""
    state = None
    events = store.db.execute("SELECT event FROM journal WHERE branch=? ORDER BY sequence", (branch,))
    for (raw,) in events:
        event = json_words.loads(raw)
        op = event["op"]
        if op == "open-membrane":
            if state is not None:
                raise ValueError("membrane journal contains two openings")
            state = _at_birth(store, live, event)
        elif op in ("edit-membrane", "membrane-channel"):
            if state is None:
                raise ValueError("membrane journal records a turn before its opening")
            i = membrane_store.at(state, event["index"])
            before = state["view"]
            if op == "edit-membrane":
                kind = _edit(state, i, event)
            else:
                kind = _observation(store, branch, state, i, event)
            state["revision"] += 1
            membrane_store.refresh(store, branch, state, changed_index=i)
            membrane_feed.append(store, branch, state["revision"], i, kind, before, state["view"])
    if state is None or any(packed(state[k]) != packed(live[k]) for k in ("revision", "bindings", "reads")):
        raise ValueError("replayed membrane history differs from the persisted branch")
    count, = store.db.execute("SELECT count(*) FROM membrane_events WHERE branch=?", (branch,)).fetchone()
    if count != state["revision"]:
        raise ValueError("membrane feed contains entries outside its recorded revisions")
    prior = live["view"]
    keys = {"status", "subjects", "observations"}
    if prior["status"] == "ready":
        keys.update(("key", "version", "value", "citations"))
    # Earlier snapshots can omit the per-slot blocker cache. Compare every
    # blocker detail they actually recorded, including the first obstruction.
    keys.update(prior.keys() & {"blockers", "index", "missing", "name", "generation"})
    if any(k not in prior or k not in state["view"]
           or packed(state["view"][k]) != packed(prior[k]) for k in keys):
        raise ValueError("replayed membrane view differs from the persisted branch")
