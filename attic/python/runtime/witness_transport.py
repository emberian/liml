"""Resident-directed transport between observations in one witness family.

The owner journals the original replayable membership receipts. A later cut
can use the previous composed theorem or reach further back for a culled case.
Only selected, exactly matching case contracts enter the new theorem.
"""
import json

from . import foliation, foliation_store, language
from .history_extension import is_descendant

SCHEMA = """
CREATE TABLE IF NOT EXISTS witness_origins (
  branch TEXT NOT NULL, hole INTEGER NOT NULL, family TEXT NOT NULL,
  digest TEXT NOT NULL, receipt TEXT NOT NULL,
  PRIMARY KEY(branch,hole,family,digest)
);
"""


def certified_claim(fill):
    return fill.get("claim", fill["question"]["claim"])


def origins(store, branch, index, hole):
    fill = hole["fill"]
    sources = {fill["event_sha256"]: {"claim": certified_claim(fill), "proof": fill["proof"]}}
    family = hole.get("transport_family", fill["question"]["slot"])
    rows = store.db.execute(
        "SELECT digest,receipt FROM witness_origins WHERE branch=? AND hole=? AND family=? ORDER BY rowid",
        (branch, index, str(family)))
    for digest, data in rows:
        if digest not in sources:
            sources[digest] = json.loads(data)
    return sources


def remember(store, branch, index, family, claim, proof):
    store.db.execute("INSERT OR IGNORE INTO witness_origins VALUES (?,?,?,?,?)",
                     (branch, index, str(family), proof["event_sha256"],
                      json.dumps({"claim": claim, "proof": proof}, separators=(",", ":"))))


def route(store, branch, index, hole, address, rows, tape):
    """Choose source theorems for target rows. None entries are remote premises."""
    fill = hole.get("fill")
    if fill is None or tape is None:
        return None
    q = fill["question"]
    before, target = certified_claim(fill), address["claim"]
    old_scope, new_scope = before["scope"], target["scope"]
    # The version, owner, branch and lexical anchor form the stable prefix
    # of make_claim. The next word names an owner-sealed history root.
    if q["world"] != address["world"] or q["root"] != address["root"] or old_scope[:4] != new_scope[:4]:
        return None
    if not is_descendant(old_scope[4], new_scope[4], lambda r: foliation_store.history(store, r)["parent"]):
        return None
    by_row = {}
    for digest, source in origins(store, branch, index, hole).items():
        for event, options in source["claim"]["cases"]:
            by_row.setdefault((event, tuple(options)), digest)
    archive = [[event, list(options)] for event, options in by_row]
    candidate = fill["witness"]
    selected = set(language.transport_selection(
        store.kernel, rows, tape, before, target, candidate,
        archived_ids={event for event, _opts in archive}))
    mask = foliation.transport_mask(store.kernel, candidate, archive, target["cases"])
    routes = [by_row[event, tuple(opts)] if known and event in selected else None
              for (event, opts), known in zip(target["cases"], mask)]
    unseen = [row[0] for row, known in zip(target["cases"], mask) if not known]
    return {"target": address, "routes": routes, "unseen": unseen, "source_event_sha256": fill["event_sha256"]}


def missing(job):
    return [row for row, digest in zip(job["target"]["claim"]["cases"], job["routes"])
            if digest is None]


def trace(job, delta=None):
    cases = job["target"]["claim"]["cases"]
    sources = [[event, digest] for (event, _), digest in zip(cases, job["routes"]) if digest is not None]
    result = {"source_event_sha256": job["source_event_sha256"], "sources": sources,
              "carried": [event for event, _ in sources], "residual": [row[0] for row in missing(job)]}
    if "unseen" in job:
        result["unseen"] = job["unseen"]
    if delta:
        result["delta_event_sha256"] = delta["proof"]["event_sha256"]
    return result


def proof_inputs(store, branch, index, hole, job, delta):
    """Capture source proofs before releasing the read transaction for Candle."""
    sources = origins(store, branch, index, hole)
    ordered, source_indices, indices = [], {}, []
    for digest in job["routes"]:
        if digest not in source_indices:
            source_indices[digest] = len(ordered)
            ordered.append(delta if digest is None else sources[digest])
        indices.append(source_indices[digest])
    if any(item is None for item in ordered):
        raise ValueError("missing transport premise")
    return job["target"]["claim"], hole["fill"]["witness"], ordered, indices


def replay(inputs):
    from candle.transport import compose
    target, witness, sources, indices = inputs
    return compose(target, witness, sources, source_for_case=indices)


def bind(store, branch, index, hole, job, q, proof, delta):
    fill = hole["fill"]
    family = hole.setdefault("transport_family", fill["question"]["slot"])
    if "claim" not in fill:
        remember(store, branch, index, family, certified_claim(fill), fill["proof"])
    # An authored refresh may reattest every old row at each new clock. Its
    # receipt remains in the fill and journal; the retrieval index needs one
    # original proof per known contract, regardless of the number of clocks.
    if delta and job.get("unseen", True):
        remember(store, branch, index, family, delta["claim"], delta["proof"])
    hole.update(status="filled",
                fill={"question": q, "witness": fill["witness"], "proof": proof,
                      "event_sha256": proof["event_sha256"], "claim": job["target"]["claim"],
                      "transport": trace(job, delta)})
    hole.pop("no_offer", None)
