"""Transfer an open dependent reply and admit one field at a time at its current cut."""
from calculus.check import check
from calculus.notation import fields, nat, sequence
from calculus.reply import archive_parts
from . import conversion_replies, field_provenance, growing_requests as growth, json_words, observed_run
from . import field_forecast, field_forecast_donor as donor, field_forecast_store as forecast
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


def completed_conversion(store, conversion):
    """Recover a target flight from its local, completed request and delivered answer."""
    branch = decimal_text(conversion)
    state = store.state(branch)
    if state.get("kind") != "conversion" or not state["completed"] or not state["answer"]:
        raise ValueError("dependent fields require a completed local conversion with a pinned actual reply")
    answer, completed = state["answer"], state["completed"]
    q = answer["question"]
    delivered = store.one("SELECT reply FROM conversion_deliveries WHERE branch=? AND slot=?",
                          branch, decimal_text(nat(q["slot"])))
    if (packed(delivered) != packed(answer) or packed(q) != packed(completed["ticket"])
            or (q["caller"], q["branch"]) != (store.world, conversion)
            or {k: q[k] for k in ("world", "root")} != state["reply_provider"]
            or q["offer"] != state["offer"] or answer["reply"] != completed["reply"]):
        raise ValueError("local conversion does not reproduce the delivered flight")
    return dict(world=store.world, branch=conversion, issued=state["issued"], answer=answer), completed


def bind_receipt(base, completed, decision):
    base["receipt"] = {k: completed[k] for k in decision["receipt"]}
    check_receipt(base, decision)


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
    base, completed_conversion_result = completed_conversion(store, conversion)
    cut = growth.current_cut(store)
    decision = judge(store, cut, [], base=base, schema=req["schema"])
    out = result(decision, cut, 0)
    if decision["status"] in ("returned", "awaiting-field"):
        bind_receipt(base, completed_conversion_result, decision)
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
    fields(req, ["op", "branch", "revision", source] if supply else ["op", "branch"],
           ["filling", "charts"] if supply else [])
    revision = state["revision"]
    if supply:
        expected, supplied = nat(req["revision"]), nat(req[source])
        # A retry must name the same producing run, even when two runs yielded the same number.
        charts = sequence(req.get("charts", []), "forecast charts")
        filling = [nat(n) for n in sequence(req["filling"], "forecast filling")] if "filling" in req else None
        if expected != revision:
            prior = store.db.execute("SELECT submission,outcome FROM field_inputs WHERE branch=? AND revision=?",
                                     (branch, decimal_text(expected))).fetchone()
            if prior:
                record = next((r for r in state.get("forecast_receipts", []) if r["revision"] == expected), None)
                path = record["guard"].get("charts", []) if record is not None else []
                if packed(charts) != packed(path):
                    raise ValueError("field retry names a different forecast chart history")
                if record is not None:
                    filling = field_forecast.input_filling(forecast.external_arity(record["guard"]), record["value"], filling)
                if prior[0] == submission(source, supplied, filling, charts):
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
    suspended = forecast.before_advance(store, branch, state, req, cut, supplied if supply else None)
    if suspended is not None:
        return suspended
    decision = judge(store, cut, extra, archive=state["archive"])
    out = result(decision, cut, revision)
    if not supply or decision["status"] not in ("returned", "awaiting-field"):
        return out
    check_receipt(state["base"], decision)
    guard_record = forecast.spent(store, branch, state, revision, req, cut, supplied, decision)
    if guard_record is not None:
        state.setdefault("forecast_receipts", []).append(guard_record)
        filling = guard_record["filling"]
    intent = submission(source, req[source], filling, charts)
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


def submission(source, value, filling, charts):
    if filling is None:
        return packed({"from_capsule": value}) if source == "from_capsule" else decimal_text(value)
    entry = {source: value, "filling": filling}
    if charts:
        entry["charts"] = charts
    return packed(entry)


def checkpoint(store, branch, state, root):
    if state.get("kind") != "fields" or state["completed"] is not None:
        raise ValueError("only an open field protocol can be sealed")
    image = {k: state[k] for k in ("base", "schema", "revision", "archive", "last_cut")}
    image.update(world=store.world, root=root, branch=decimal_integer(branch), input_runs=state.get("input_runs", []))
    if state.get("origin") is not None:
        image["origin"] = state["origin"]
    if "regraft" in state:
        image["regraft"] = state["regraft"]
    guard = forecast.portable(state)
    if guard is not None:
        image["forecast_guard"] = guard
        offer = donor.portable_offer(state["forecast_guard"])
        if offer is not None:
            image["forecast_offer"] = offer
    if state.get("forecast_receipts"):
        image["forecast_receipts"] = state["forecast_receipts"]
    return image


def check_guard_pin(image, state):
    guard = forecast.portable(state)
    if (guard is not None and image["revision"] == state["revision"]
            and packed(image.get("forecast_guard")) != packed(guard)):
        raise ValueError("this immutable root predates the guard on the current revision; seal a new root")


def seal(store, branch, state, root):
    root_id = decimal_text(nat(root))
    known = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if known is not None:
        if known["kind"] == "fields" and known["archive"]["branch"] == decimal_integer(branch):
            check_guard_pin(known["archive"], state)
            return known["archive"]
        raise ValueError("immutable root already has different contents")
    image = checkpoint(store, branch, state, root)
    store.db.execute("INSERT INTO roots VALUES (?,?)", (root_id, packed(dict(kind="fields", archive=image))))
    store.event(branch, op="seal-fields", root=root, revision=state["revision"])
    return image


def verify_origin(store, image, received):
    origin = fields(image["origin"], ["world", "branch", "root"])
    world, branch, root = (nat(origin[k]) for k in ("world", "branch", "root"))
    if world == image["world"]:
        raise ValueError("a field handoff must change custody")
    if image["world"] == store.world and store.state(decimal_text(image["branch"])).get("origin") != origin:
        raise ValueError("field handoff differs from its local journal")
    if world == store.world:
        publication = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
        if not publication or publication["kind"] != "fields":
            raise ValueError("field handoff has no corresponding local source pin")
        prior = publication["archive"]
    else:
        prior = store.one("SELECT image FROM field_imports WHERE world=? AND root=?",
                          decimal_text(world), decimal_text(root))
        if prior is None:
            return
    prefix, _ = archive_parts(prior["archive"])
    inherited_runs = [item for item in image.get("input_runs", []) if item["index"] < len(prefix)]
    if ((prior["world"], prior["branch"], prior["root"]) != (world, branch, root)
            or prefix != received[:len(prefix)]
            or packed(prior.get("input_runs", [])) != packed(inherited_runs)
            or packed(prior.get("forecast_receipts", [])) != packed(
                [r for r in image.get("forecast_receipts", []) if r["revision"] < len(prefix)])
            or any(packed(prior.get(k)) != packed(image.get(k)) for k in ("base", "schema", "regraft"))):
        raise ValueError("field handoff differs from its pinned source checkpoint")
    check_inherited_guard(prior, image)


def check_inherited_guard(source, image, *, direct=True):
    spec = source.get("forecast_guard")
    if spec is None:
        return
    revision = source["revision"]
    if revision == image["revision"]:
        target = image.get("forecast_guard")
        field, offer = image["archive"], image.get("forecast_offer")
        custodian = image["world"], image["branch"]
    else:
        record = next((r for r in image.get("forecast_receipts", []) if r["revision"] == revision), None)
        target = forecast.portable({"forecast_guard": record["guard"]}) if record is not None else None
        field = record["guard"]["question"]["field"] if record else None
        offer = donor.portable_offer(record["guard"]) if record else None
        custodian = (record["world"], record["branch"]) if record else None
    # A consumer can add caller-side maps. The maps inherited from its source
    # must still appear verbatim, in order, at the donor end of the chain.
    previous = spec.get("charts", [])
    path = target.get("charts", []) if target else []
    suffix = path[len(path) - len(previous):]
    if (target is None or len(path) < len(previous) or packed(suffix) != packed(previous)
            or any(packed(target[k]) != packed(spec[k]) for k in ("provider", "arity", "slots", "event"))):
        raise ValueError("field ancestry lost the experiment or provider of the inherited forecast")
    if path and source.get("forecast_offer") is not None and packed(field) == packed(source["archive"]):
        if packed(source["forecast_offer"]) != packed(offer):
            # A direct uncharted child may have fetched its own offer before
            # installing a chart. A previously charted source carries its proof.
            addressed = offer and (offer["question"]["caller"], offer["question"]["branch"]) == custodian
            if previous or (direct and not addressed):
                raise ValueError("field ancestry lost the original addressed charted forecast offer")


def verify_checkpoint(store, image):
    base = fields(image["base"], ["world", "branch", "issued", "answer", "receipt"])
    answer = fields(base["answer"], ["question", "reply"])
    nat(answer["reply"])
    q = fields(answer["question"], ["caller", "branch", "slot", "world", "root", "offer", "archive"])
    if (nat(base["world"]), nat(base["branch"])) != (nat(q["caller"]), nat(q["branch"])):
        raise ValueError("pinned answer came from another conversion branch")
    if base["world"] == store.world:
        local, completed = completed_conversion(store, base["branch"])
        if (any(packed(local[k]) != packed(base[k]) for k in local)
                or any(completed.get(k) != v for k, v in base["receipt"].items())):
            raise ValueError("field archive differs from the conversion recorded by its custodian")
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
    if "forecast_guard" in image:
        spec = forecast.validate_spec(image["forecast_guard"])
        target_arity = spec["arity"]
        for chart in reversed(spec.get("charts", [])):
            field_forecast.check_chart(store, chart, target_arity)
            target_arity = chart["arity"]
    if "forecast_offer" in image:
        if "forecast_guard" not in image:
            raise ValueError("a sealed forecast offer requires its guard")
        subject = forecast.question(image["world"], image["branch"], image["revision"],
                                    image["archive"], image["forecast_guard"])
        donor.bind_carried(store, subject, image["forecast_offer"])
    prefix = historical["received_fields"]
    prior_revision = -1
    for record in sequence(image.get("forecast_receipts", []), "forecast receipts"):
        revision = nat(record["revision"])
        if not prior_revision < revision < len(prefix):
            raise ValueError("forecast receipts must name distinct consumed fields in order")
        prior_revision = revision
        cut = record["cut"]
        before = judge(store, cut, prefix[:revision], base=base, schema=image["schema"])
        if before["status"] != "awaiting-field":
            raise ValueError("forecast receipt does not identify an open predecessor at its recorded cut")
        forecast.audit_spent(store, record, before["archive"], prefix[revision], base)
    seen = set()
    for item in sequence(image.get("input_runs", []), "field input origins"):
        fields(item, ["index", "run"])
        index = nat(item["index"])
        if index >= len(historical["received_fields"]) or index in seen:
            raise ValueError("field input provenance has no unique consumed index")
        if observed_run.verify(store, item["run"])["value"] != historical["received_fields"][index]:
            raise ValueError("historical capsule produced a different field value")
        seen.add(index)
    if "origin" in image:
        verify_origin(store, image, historical["received_fields"])
    return historical


def validate(store, image):
    return field_provenance.verify(store, image)


def inherited_spec(image, options):
    spec = image.get("forecast_guard")
    if "chart" in options:
        if spec is None:
            raise ValueError("a handed-off forecast chart needs a guarded source")
        spec = forecast.validate_spec(dict(spec, charts=[options["chart"], *spec.get("charts", [])]))
    return spec


def inherit_guard(store, branch, state, image, options):
    spec = inherited_spec(image, options)
    if "chart" in options:
        previous = image["forecast_guard"]
        arity = field_forecast.validate_charts(previous.get("charts", []), previous["arity"])
        field_forecast.check_chart(store, options["chart"], arity)
    forecast.inherit(store, branch, state, spec)
    if (spec and spec.get("charts") and "forecast_offer" in image
            and packed(state["archive"]) == packed(image["archive"])):
        forecast.attach_carried(store, state["forecast_guard"], image["forecast_offer"])


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"], ["chart"])
    image = fields(req["archive"], ["world", "branch", "root", "base", "schema", "revision", "archive", "last_cut"],
                   ["input_runs", "origin", "regraft", "forecast_guard", "forecast_receipts", "forecast_offer"])
    origin = {k: nat(image[k]) for k in ("world", "branch", "root")}
    if origin["world"] == store.world:
        raise ValueError("field handoff requires a different custodian")
    registration = dict(op=req["op"], origin=origin, image=digest(image))
    if "chart" in req:
        inherited_spec(image, req)
        registration["chart"] = req["chart"]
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
    if "regraft" in image:
        state["regraft"] = image["regraft"]
    if image.get("forecast_receipts"):
        state["forecast_receipts"] = image["forecast_receipts"]
    inherit_guard(store, branch, state, image, registration)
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
    if req["op"] == "supply-field" and "field_resident" in state:
        raise ValueError("supply this paired field through its addressed resident")
    if req["op"] in ("supply-field", "tick"):
        return advance(store, branch, state, req)
    raise ValueError("unknown field resident operation")
