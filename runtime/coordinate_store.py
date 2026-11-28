"""A separately addressed continuation of a local, already issued conversion.

An instrument reports what it measured. The receiving cut determines whether
that report and the original callback's evidence are currently admissible.
"""
from calculus.check import check
from calculus.notation import fields, nat, sequence
from . import growing_requests as growth, json_words, observed_run
from .capsule_store import digest, packed
from .conversion_store import previous
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS coordinate_deliveries (
  branch TEXT NOT NULL, slot TEXT NOT NULL, reply TEXT NOT NULL, outcome TEXT NOT NULL,
  PRIMARY KEY (branch,slot)
);
"""


def instruments(readouts, routes):
    names = {nat(row["name"]) for row in sequence(readouts, "readouts")}
    pins = {}
    for pin in sequence(routes, "instruments"):
        fields(pin, ["channel", "world", "root"])
        ch, world, root = (nat(pin[k]) for k in ("channel", "world", "root"))
        if ch not in names or ch in pins:
            raise ValueError("each instrument must name a distinct declared channel")
        pins[ch] = {"channel": ch, "world": world, "root": root}
    if not pins:
        raise ValueError("coordinate child needs an addressed instrument")
    return list(pins.values())


def source_pin(store, branch):
    parent = store.state(decimal_text(branch))
    if (parent.get("kind") != "conversion" or parent["issued"] is None or parent["answer"] is not None
            or parent["completed"] is not None):
        raise ValueError("coordinate child requires a local conversion waiting on its issued offer")
    pending = parent["pending"]
    if pending is not None and pending["kind"] != "flight":
        raise ValueError("source conversion is waiting on a different obligation")
    # A conversion issues only once; the event identifies the actual send in
    # the immutable owner journal even after the original branch has resumed.
    issue = store.db.execute(
        "SELECT sequence,event FROM journal WHERE branch=? AND json_extract(event,'$.op')='conversion-issue'",
        (decimal_text(branch),)).fetchone()
    if issue is None or json_words.loads(issue[1])["offer"] != parent["offer"]:
        raise ValueError("source branch has no matching issue in its journal")
    source = dict(world=store.world, branch=branch, sequence=issue[0], archive=parent["origin"],
                  offer=parent["offer"], reply_provider=parent["reply_provider"],
                  flight=pending["question"] if pending else None)
    return source, parent["issued"]


def start(store, branch, req):
    fields(req, ["op", "branch", "conversion", "scope", "domain", "readouts", "instruments"], ["history"])
    parent = nat(req["conversion"])
    chart = {k: req[k] for k in ("scope", "domain", "readouts")}
    chart["history"] = req.get("history", [])
    pins = instruments(chart["readouts"], req["instruments"])
    registration = dict(op=req["op"], conversion=parent, chart=digest(chart), instruments=pins)
    prior = previous(store, branch, registration)
    if prior is not None:
        return prior
    source, issued = source_pin(store, parent)
    cut = growth.current_cut(store)
    verdict = check(dict(op="seal-coordinate", issued=issued, facts=cut["facts"], **chart), kernel=store.kernel)
    out = dict(verdict, op=req["op"], source=source, cut_version=cut["version"], duplicate=False)
    if verdict["status"] == "sealed":
        state = dict(kind="coordinate", source=source, frame=verdict["frame"], instruments=pins,
                     reports=[], pending=None, completed=None)
        store.new_branch(branch, state)
        store.event(branch, op=req["op"], registration=registration, result=out)
    return out


def ask(store, branch, state, routes):
    if state["pending"] is None:
        pin = routes[0]
        question = dict(pin, caller=store.world, branch=decimal_integer(branch),
                        slot=len(state["reports"]), frame=state["frame"])
        state["pending"] = question
        store.save(branch, state)
        store.event(branch, op="ask-measurement", channel=pin["channel"], slot=question["slot"],
                    world=pin["world"], root=pin["root"])
    return dict(op="ask-measurement", question=state["pending"])


def run(store, branch, state, *, schedule):
    if state["completed"] is not None:
        return dict(state["completed"], duplicate=True)
    reports = state["reports"]
    if not reports:
        return ask(store, branch, state, state["instruments"])
    cut = growth.current_cut(store)
    values = [[r["channel"], r["value"]] for r in reports]
    decision = check(dict(op="return-coordinate", frame=state["frame"], observations=values,
                          facts=cut["facts"]), kernel=store.kernel)
    out = dict(decision, op="coordinate-" + decision["status"], cut_version=cut["version"], duplicate=False)
    if decision["status"] == "returned":
        offer = [decision[k] for k in ("key", "source_port", "port", "clock_code", "source_warrant", "warrant")]
        if offer != state["source"]["offer"]:
            raise RuntimeError("coordinate return does not reproduce the parent's issued offer")
        state["completed"] = dict(out, source=state["source"], reports=reports)
        store.save(branch, state)
        store.event(branch, op="coordinate-return", cut_version=cut["version"], receipt=decision, reports=reports)
        return state["completed"]
    if schedule and decision["status"] == "ambiguous":
        pins = [p for p in state["instruments"] if p["channel"] in decision["discriminators"]]
        if pins:
            return ask(store, branch, state, pins)
    return out


def deliver(store, branch, state, reply):
    fields(reply, ["question", "value"], ["run"])
    q, value = reply["question"], nat(reply["value"])
    fields(q, ["caller", "branch", "slot", "channel", "world", "root", "frame"])
    slot = decimal_text(nat(q["slot"]))
    if (nat(q["caller"]), nat(q["branch"])) != (store.world, decimal_integer(branch)):
        raise ValueError("measurement belongs to another branch")
    accepted = store.db.execute("SELECT reply,outcome FROM coordinate_deliveries WHERE branch=? AND slot=?",
                                (branch, slot)).fetchone()
    if accepted:
        if accepted[0] != packed(reply):
            raise ValueError("another measurement already occupies this slot")
        return dict(json_words.loads(accepted[1]), duplicate=True)
    if state["completed"] is not None or packed(q) != packed(state["pending"]):
        raise ValueError("measurement does not answer the outstanding instrument question")
    report = {k: q[k] for k in ("slot", "world", "root", "channel")} | {"value": value}
    if "run" in reply:
        producing_run = reply["run"]
        receipt = observed_run.verify(store, producing_run)
        if producing_run["world"] != q["world"] or receipt["value"] != value:
            raise ValueError("measurement does not reproduce the named instrument's terminal value")
        report["run"] = producing_run
    state["reports"].append(report)
    state["pending"] = None
    store.save(branch, state)
    store.event(branch, op="measurement-recorded", slot=q["slot"], channel=q["channel"],
                world=q["world"], root=q["root"], value=value)
    out = run(store, branch, state, schedule=False)
    store.db.execute("INSERT INTO coordinate_deliveries VALUES (?,?,?,?)", (branch, slot, packed(reply), packed(out)))
    return out


def handle(store, branch, state, req):
    if req["op"] == "output":
        return state["completed"]
    if req["op"] in ("tick", "measurement-question"):
        fields(req, ["op", "branch"])
        return run(store, branch, state, schedule=True)
    if req["op"] == "deliver-measurement":
        fields(req, ["op", "branch", "reply"])
        return deliver(store, branch, state, req["reply"])
    raise ValueError("unknown coordinate resident operation")
