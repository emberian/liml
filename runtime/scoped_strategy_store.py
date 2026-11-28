"""Run a resident proof-selection policy against the addressed return's actual menu."""
from calculus.notation import fields, nat
from . import scoped_ground, scoped_ground_transport, scoped_strategy_program, scoped_supports
from .capsule_store import digest, packed
from .language import decimal_text
from .vat import Refused


SCHEMA = """
CREATE TABLE IF NOT EXISTS scoped_strategy_runs (
    branch TEXT NOT NULL, id TEXT NOT NULL, image TEXT NOT NULL,
    PRIMARY KEY(branch,id)
);
CREATE TABLE IF NOT EXISTS scoped_strategy_issues (
    branch TEXT NOT NULL, slot INTEGER NOT NULL, run TEXT NOT NULL,
    PRIMARY KEY(branch,slot,run)
);
"""
FORMAT = "scoped-strategy/1"


def _archive(store, branch, value):
    if isinstance(value, str):
        image = store.one("SELECT image FROM scoped_strategy_runs WHERE branch=? AND id=?", branch, value)
        if image is None:
            raise Refused("unknown support strategy checkpoint on this branch")
        return image
    return fields(value, ["format", "source", "ticket", "fact", "menu", "past"])


def _menu(store, branch, state, req):
    menu, _ = scoped_supports.read_cut(store, branch, state, req["ticket"], req["fact"])
    return dict(menu, ticket=req["ticket"], **scoped_supports.assess(menu, {"origins": [], "fresh": []}))


def handle(store, req):
    op = req["op"]
    ordinary = op == "prepare-scoped-transport"
    issuing = ordinary or op == "prepare-scoped-strategy"
    fields(req, ["op", "branch", "ticket", "fact"],
           ["bank"] if ordinary else ["resume", "source"] + ([] if issuing else ["fuel"]))
    branch = decimal_text(nat(req["branch"]))
    fact = req["fact"]
    if not isinstance(fact, list) or len(fact) != 3:
        raise Refused("expected a ground triple")
    for word in fact:
        nat(word)
    with store.transaction(read=not ordinary):
        state = store.state(branch)
        rule = scoped_ground.rule_for(state.get("live_policy", {}), fact[:2])
        mounted = (rule or {}).get("strategy")
        if ordinary and mounted is None:
            return scoped_ground_transport.prepare(store, req)
        menu = _menu(store, branch, state, req)
        previous = _archive(store, branch, req["resume"]) if "resume" in req else None

    scoped_ground.check_return_authority(store, state, branch=branch)
    source = req.get("source", previous["source"] if previous is not None else mounted)
    if source is None:
        raise Refused("supply support strategy source or mount it on the receiving proof rule")
    if mounted is not None and packed(source) != packed(mounted):
        raise Refused("different from the support strategy mounted at this cut")
    head = dict(format=FORMAT, source=source, ticket=req["ticket"], fact=req["fact"], menu=menu)
    if previous is not None and packed({k: previous[k] for k in head}) != packed(head):
        raise Refused("support strategy checkpoint belongs to a different source, ticket, fact or menu")

    decision = scoped_strategy_program.advance(store.kernel, source, menu, previous["past"] if previous else [],
                                                fuel=req.get("fuel"))
    image = dict(head, past=decision["past"])
    run = digest(image)
    result = {k: v for k, v in decision.items() if k != "past"}
    if decision["status"] != "suspended":
        coverage = scoped_supports.assess(menu, decision["bank"])
        if coverage["remaining"] != decision["remaining"] or coverage["covered"] != (decision["status"] == "complete"):
            raise Refused("resident support decision disagrees with the actual coverage clauses")
    if issuing:
        if decision["status"] != "complete":
            raise Refused(f"support strategy leaves active cases outstanding {decision['remaining']}")
        if "bank" in req and packed(req["bank"]) != packed(decision["bank"]):
            raise Refused("explicit bank differs from the mounted support strategy")

    with store.transaction():
        latest_menu = _menu(store, branch, store.state(branch), req)
        if packed(latest_menu) != packed(menu):
            raise Refused("support offers changed while the strategy was running")
        store.db.execute("INSERT OR IGNORE INTO scoped_strategy_runs(branch,id,image) VALUES (?,?,?)",
                         (branch, run, packed(image)))
        if not issuing:
            return dict(result, id=run, archive=image)
        command = {k: req[k] for k in ("branch", "ticket", "fact")}
        q = scoped_ground_transport.prepare(store, dict(command, op="prepare-scoped-transport", bank=decision["bank"]))
        if [label for label, _ in q["claim"]["cases"]] != decision["bank"]["fresh"]:
            raise Refused("issued donor rows differ from the resident's computed residual")
        new = store.db.execute("INSERT OR IGNORE INTO scoped_strategy_issues(branch,slot,run) VALUES (?,?,?)",
                               (branch, q["slot"], run))
        if new.rowcount:
            store.event(branch, op="issue-scoped-strategy", run=run, slot=q["slot"], bank=decision["bank"])
        return q
