"""Regraft a sealed open field prefix onto another locally completed flight."""
from calculus.notation import fields, nat
from . import field_forecast_store, field_provenance, field_store, growing_requests as growth, json_words
from .capsule_store import digest
from .conversion_store import previous
from .language import decimal_text


def source_checkpoint(store, pin):
    number, revision, root = (pin[k] for k in ("branch", "revision", "root"))
    branch = decimal_text(number)
    known = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if known is None:
        state = store.state(branch)
        image = field_store.checkpoint(store, branch, state, root)
        if image["revision"] != revision:
            raise ValueError("source field branch has advanced beyond the requested checkpoint")
        return image, state
    if known["kind"] != "fields":
        raise ValueError("source root already holds a different publication")
    image = known["archive"]
    if (image["world"], image["branch"], image["root"], image["revision"]) != (
            store.world, number, root, revision):
        raise ValueError("source pin identifies another open field checkpoint")
    field_store.check_guard_pin(image, store.state(branch))
    events = store.db.execute(
        "SELECT event FROM journal WHERE branch=? AND json_extract(event,'$.op')='seal-fields'", (branch,))
    for (raw,) in events:
        event = json_words.loads(raw)
        if (event["root"], event["revision"]) == (root, revision):
            return image, None
    raise ValueError("source pin has no corresponding field seal in its custodian's journal")


def start(store, branch, req):
    fields(req, ["op", "branch", "source", "conversion", "schema", "program"])
    conversion = nat(req["conversion"])
    pin = fields(req["source"], ["branch", "revision", "root"])
    source = {k: nat(v) for k, v in pin.items()}
    schema, program = req["schema"], req["program"]
    registration = dict(op=req["op"], source=source, conversion=conversion, schema=digest(schema),
                        program=digest(program))
    old = previous(store, branch, registration)
    if old is not None:
        return old

    image, unsealed = source_checkpoint(store, source)
    field_store.validate(store, image)
    base, completed = field_store.completed_conversion(store, conversion)
    cut = dict(growth.current_cut(store), world=store.world)
    moved = field_provenance.admit(store, image, base, schema, program, cut)
    out = dict(moved, op=req["op"], source=source, conversion=conversion,
               cut_version=cut["version"], duplicate=False)
    if not moved["accepted"]:
        return out

    field_store.bind_receipt(base, completed, moved)
    mapped, revision = moved["mapped_fields"], image["revision"]
    if len(mapped) != revision or mapped != moved["received_fields"]:
        raise ValueError("transport did not account for every old field")
    done = moved["status"] == "returned"
    if done and "forecast_guard" in image:
        raise ValueError("regraft would terminate before consuming the guarded field")
    out["revision"] = revision
    # A failed edit leaves the root free. On success the source seal and new
    # child share the same store transaction, even if the target is terminal.
    if unsealed is not None:
        field_store.seal(store, decimal_text(source["branch"]), unsealed, source["root"])
    state = dict(kind="fields", base=base, schema=schema, revision=revision, input_runs=[],
                 origin=None, regraft=dict(source=image, program=program, cut=cut),
                 archive=moved.get("archive"), last_cut=cut, completed=out if done else None)
    if "forecast_guard" in image:
        field_forecast_store.inherit(store, branch, state, image["forecast_guard"])
    store.new_branch(branch, state)
    store.event(branch, op=req["op"], registration=registration, result=out)
    if done:
        store.event(branch, op="fields-return", revision=revision, cut_version=cut["version"], value=out["value"])
    return out
