"""Transfer an open dependent reply and admit one field at a time at its current cut."""
from calculus.check import check
from calculus.notation import fields, nat, sequence
from . import conversion_replies, growing_requests as growth, json_words, observed_run
from .capsule_store import digest, packed
from .conversion_store import previous
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS field_inputs (
  branch TEXT NOT NULL, revision TEXT NOT NULL, submission TEXT NOT NULL, outcome TEXT NOT NULL,
  PRIMARY KEY(branch,revision)
);
CREATE TABLE IF NOT EXISTS field_imports (
  world TEXT NOT NULL, root TEXT NOT NULL, image TEXT NOT NULL, PRIMARY KEY(world,root)
);
"""


def judge(store, cut, extra, *, base=None, schema=None, archive=None):
    source = ({"archive": archive} if archive is not None else
              {"issued": base["issued"], "reply": base["answer"]["reply"], "schema": schema})
    return check({"op": "receive-fields", **source, "facts": cut["facts"], "extra": extra}, kernel=store.kernel)


def check_receipt(base, decision):
    receipt = decision["receipt"]
    if (packed(receipt) != packed(base["receipt"]) or receipt["reply"] != base["answer"]["reply"]
            or base["answer"]["question"]["offer"] != [receipt[k] for k in
                ("key", "source_port", "port", "clock_code", "source_warrant", "warrant")]):
        raise ValueError("field protocol does not reproduce the pinned conversion return")


def result(decision, cut, revision):
    return dict(decision, op="fields-" + decision["status"], revision=revision,
                cut_version=cut["version"], duplicate=False)


def start(store, branch, req):
    fields(req, ["op", "branch", "conversion", "schema"])
    conversion = nat(req["conversion"])
    registration = dict(op=req["op"], conversion=conversion, schema=digest(req["schema"]))
    old = previous(store, branch, registration)
    if old is not None:
        return old
    parent = store.state(decimal_text(conversion))
    if parent.get("kind") != "conversion" or not parent["completed"] or not parent["answer"]:
        raise ValueError("dependent fields require a completed local conversion with a pinned actual reply")
    cut = growth.current_cut(store)
    base = dict(world=store.world, branch=conversion, issued=parent["issued"], answer=parent["answer"])
    decision = judge(store, cut, [], base=base, schema=req["schema"])
    out = result(decision, cut, 0)
    if decision["status"] in ("returned", "awaiting-field"):
        base["receipt"] = {k: parent["completed"][k] for k in decision["receipt"]}
        check_receipt(base, decision)
        completed = out if decision["status"] == "returned" else None
        state = dict(kind="fields", base=base, schema=req["schema"], origin=None, revision=0, input_runs=[],
                     archive=decision.get("archive"), last_cut=dict(cut, world=store.world), completed=completed)
        store.new_branch(branch, state)
        store.event(branch, op=req["op"], registration=registration, result=out)
        if completed:
            store.event(branch, op="fields-return", revision=0, cut_version=cut["version"], value=out["value"])
    return out


def advance(store, branch, state, req):
    supply = req["op"] == "supply-field"
    source = "from_capsule" if "from_capsule" in req else "value"
    fields(req, ["op", "branch", "revision", source] if supply else ["op", "branch"])
    revision = state["revision"]
    if supply:
        expected, supplied = nat(req["revision"]), nat(req[source])
        # A retry must name the same producing run, even when two runs yielded the same number.
        intent = packed({"from_capsule": supplied}) if source == "from_capsule" else decimal_text(supplied)
        if expected != revision:
            prior = store.db.execute("SELECT submission,outcome FROM field_inputs WHERE branch=? AND revision=?",
                                     (branch, decimal_text(expected))).fetchone()
            if prior and prior[0] == intent:
                return dict(json_words.loads(prior[1]), duplicate=True)
            raise ValueError("field revision already consumed another value or is outside this custodian's history")
    if state["completed"] is not None:
        if supply:
            raise ValueError("the typed reply is complete")
        return dict(state["completed"], duplicate=True)
    cut = growth.current_cut(store)
    run = None
    extra = []
    if supply:
        if source == "from_capsule":
            run = observed_run.capture(store, supplied)
            supplied = observed_run.verify(store, run)["value"]
        extra = [supplied]
    decision = judge(store, cut, extra, archive=state["archive"])
    out = result(decision, cut, revision)
    if not supply or decision["status"] not in ("returned", "awaiting-field"):
        return out
    check_receipt(state["base"], decision)
    out["revision"] = revision + 1
    state.update(revision=out["revision"], archive=decision.get("archive"), last_cut=dict(cut, world=store.world))
    if run is not None:
        state.setdefault("input_runs", []).append({"index": revision, "run": run})
    if decision["status"] == "returned":
        state["completed"] = out
    store.db.execute("INSERT INTO field_inputs VALUES (?,?,?,?)",
                     (branch, decimal_text(revision), intent, packed(out)))
    store.save(branch, state)
    store.event(branch, op="supply-field", revision=revision, value=supplied, cut_version=cut["version"])
    if state["completed"]:
        store.event(branch, op="fields-return", revision=out["revision"], cut_version=cut["version"], value=out["value"])
    return out


def seal(store, branch, state, root):
    root_id = decimal_text(nat(root))
    known = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if known is not None:
        if known["kind"] == "fields" and known["archive"]["branch"] == decimal_integer(branch):
            return known["archive"]
        raise ValueError("immutable root already has different contents")
    if state["completed"] is not None:
        raise ValueError("only an open field protocol can be sealed")
    image = {k: state[k] for k in ("base", "schema", "revision", "archive", "last_cut")}
    image.update(world=store.world, root=root, branch=decimal_integer(branch), input_runs=state.get("input_runs", []))
    store.db.execute("INSERT INTO roots VALUES (?,?)", (root_id, packed(dict(kind="fields", archive=image))))
    store.event(branch, op="seal-fields", root=root, revision=state["revision"])
    return image


def validate(store, image):
    base = fields(image["base"], ["world", "branch", "issued", "answer", "receipt"])
    answer = fields(base["answer"], ["question", "reply"])
    nat(answer["reply"])
    q = fields(answer["question"], ["caller", "branch", "slot", "world", "root", "offer", "archive"])
    if (nat(base["world"]), nat(base["branch"])) != (nat(q["caller"]), nat(q["branch"])):
        raise ValueError("pinned answer came from another conversion branch")
    world, slot = nat(q["world"]), nat(q["slot"])
    nat(q["root"])
    if world == store.world and conversion_replies.recall(store, q["caller"], q["branch"], slot) != answer:
        raise ValueError("field archive does not contain this producer's original answer")
    cut = fields(image["last_cut"], ["world", "version", "facts"])
    nat(cut["world"])
    nat(cut["version"])
    historical = judge(store, cut, [], archive=image["archive"])
    if historical["status"] != "awaiting-field" or len(historical["received_fields"]) != nat(image["revision"]):
        raise ValueError("field archive does not reproduce its admitted prefix")
    # Reconstruct independently from the issued request, the actual answer,
    # the authored schema and the consumed fields at their last admitted cut.
    replay = judge(store, cut, historical["received_fields"], base=base, schema=image["schema"])
    if packed(replay) != packed(historical) or packed(historical["archive"]) != packed(image["archive"]):
        raise ValueError("field archive differs from its issued request, schema or input prefix")
    check_receipt(base, historical)
    seen = set()
    for item in sequence(image.get("input_runs", []), "field input origins"):
        fields(item, ["index", "run"])
        index = nat(item["index"])
        if index >= len(historical["received_fields"]) or index in seen:
            raise ValueError("field input provenance has no unique consumed index")
        if observed_run.verify(store, item["run"])["value"] != historical["received_fields"][index]:
            raise ValueError("historical capsule produced a different field value")
        seen.add(index)


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"])
    image = fields(req["archive"], ["world", "branch", "root", "base", "schema", "revision", "archive", "last_cut"], ["input_runs"])
    origin = {k: nat(image[k]) for k in ("world", "branch", "root")}
    if origin["world"] == store.world:
        raise ValueError("field handoff requires a different custodian")
    registration = dict(op=req["op"], origin=origin, image=digest(image))
    old = previous(store, branch, registration)
    if old is not None:
        return old
    address = decimal_text(origin["world"]), decimal_text(origin["root"])
    encoded = packed(image)
    known = store.db.execute("SELECT image FROM field_imports WHERE world=? AND root=?", address).fetchone()
    if known is None:
        validate(store, image)
        store.db.execute("INSERT INTO field_imports VALUES (?,?,?)", (*address, encoded))
    elif known[0] != encoded:
        raise ValueError("a different field checkpoint already occupies the source pin")
    state = {k: image[k] for k in ("base", "schema", "revision", "archive", "last_cut")}
    state.update(kind="fields", completed=None, origin=origin, input_runs=image.get("input_runs", []))
    cut = growth.current_cut(store)
    live = judge(store, cut, [], archive=state["archive"])
    out = dict(op=req["op"], status="installed", origin=origin, revision=state["revision"],
               decision=result(live, cut, state["revision"]), duplicate=False)
    store.new_branch(branch, state)
    store.event(branch, op=req["op"], registration=registration, result=out)
    return out


def handle(store, branch, state, req):
    if req["op"] == "output":
        return state["completed"]
    if req["op"] == "seal-fields":
        return seal(store, branch, state, req["root"])
    if req["op"] in ("supply-field", "tick"):
        return advance(store, branch, state, req)
    raise ValueError("unknown field resident operation")
