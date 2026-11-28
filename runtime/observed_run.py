"""Preserve the observed result of a completed local query without transferring its authority."""
from calculus.check import check
from calculus.notation import fields, nat, sequence
from . import capsule_evidence
from .language import decimal_text


def capture(store, branch):
    """Take the logical and physical history from an immutable terminal journal."""
    state = store.state(decimal_text(branch))
    completed = state.get("completed")
    if state.get("kind") != "capsule" or not completed or completed["status"] not in ("value", "wrote"):
        raise ValueError("run provenance requires a completed query capsule")
    cut = capsule_evidence.cut(store, {"op": "capsule-cut", "version": completed["cut_version"]})
    terminal = {k: completed[k] for k in ("status", "value", "grant") if k in completed}
    grants = []
    if terminal["status"] == "wrote":
        if terminal["grant"] not in cut["grants"]:
            raise ValueError("missing historical grant at the run origin")
        grants = [terminal["grant"]]
    return dict(world=store.world, branch=branch, cut_version=cut["version"], program=state["program"],
                entry=state["entry"], prefix=state["prefix"], raw_prefix=state.get("raw_prefix", state["prefix"]),
                charts=cut["charts"], grants=grants, terminal=terminal,
                origin=state["origin"], evidence=state["evidence"])


def verify(store, run):
    """Replay a historical terminal and check its addressed evidence at any known issuer."""
    fields(run, ["world", "branch", "cut_version", "program", "entry", "prefix", "raw_prefix",
                 "charts", "grants", "terminal"], ["origin", "evidence"])
    for key in ("world", "branch", "cut_version"):
        nat(run[key])
    # A query can be asked more than once. The read model has one physical
    # fact for the key, while the logical clock keeps every observation.
    observed = dict.fromkeys(map(tuple, sequence(run["raw_prefix"], "physical history")))
    facts = [list(row) for row in observed]
    for offer in sequence(run.get("evidence", []), "historical capsule offers"):
        capsule_evidence.check_offer(store, offer)
        if tuple(offer["row"]) not in observed:
            raise ValueError("historical offer supplied an unobserved row")
    receipt = check({"op": "resume-capsule", "program": run["program"], "entry": run["entry"],
                     "prefix": run["prefix"], "facts": facts, "grants": run["grants"],
                     "charts": run["charts"], "budget": 0}, kernel=store.kernel)
    labels = ["status", "value"] + (["grant"] if receipt["status"] == "wrote" else [])
    if (receipt["status"] not in ("value", "wrote") or receipt["prefix"] != run["prefix"]
            or receipt["raw_prefix"] != run["raw_prefix"]
            or {k: receipt[k] for k in labels} != run["terminal"]):
        raise ValueError("capsule origin does not replay its terminal observation")
    return receipt
