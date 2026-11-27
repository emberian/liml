"""Project one owner vat's journal to an offline, pickable spatial encounter."""

import argparse
import json
import math
import sqlite3
from contextlib import closing
from pathlib import Path


def _case_ids(claim):
    return {str(case[0]) for case in claim.get("cases", [])}


def _lineage(db, branch):
    # A fork cites an immutable prefix of its parent. Later parent
    # observations must never become the child's displayed cut.
    lineage = []
    upper = None
    while True:
        lineage.append((branch, upper))
        head = db.execute("SELECT event FROM journal WHERE branch=? ORDER BY sequence LIMIT 1",
                          (branch,)).fetchone()
        first = json.loads(head[0]) if head else {}
        if first.get("op") != "fork":
            break
        parent = first["parent"]
        branch, upper = str(parent["branch"]), parent["sequence"]
    for origin, upper in reversed(lineage):
        rows = db.execute("SELECT sequence,event FROM journal WHERE branch=? "
                          "AND (? IS NULL OR sequence<=?) ORDER BY sequence",
                          (origin, upper, upper))
        for sequence, encoded in rows:
            yield origin, sequence, json.loads(encoded)


def _evidence(event):
    """Project the latest guarded operation into per-case receipt references."""
    op = event["op"]
    ask = event.get("question", {}).get("claim", {})
    claim = event.get("claim", ask)
    marks = {}
    transport = event.get("transport", {})
    carried = {str(eid) for eid in transport.get("carried", [])}
    sources = {str(eid): digest for eid, digest in transport.get("sources", [])}
    if op in ("ask-witness", "compose-witness"):
        label = "Preparing transport" if op == "compose-witness" else "Witness requested"
        marks = {eid: {"status": "requested"} for eid in _case_ids(ask)}
        # A planned reuse has yet to produce the destination theorem.
        for eid in carried:
            marks[eid] = {"status": "pending"}
    elif op == "witness-blocked":
        label = "No witness returned"
        marks = {eid: {"status": "blocked"} for eid in _case_ids(ask)}
    elif op == "witness-stale":
        label = "Reply out of scope"
        marks = {eid: {"status": "stale"} for eid in _case_ids(ask)}
    else:
        fresh = event["verified_event"]
        label = "Evidence carried" if op == "witness-transported" else "Witness checked"
        certified = carried | {str(eid) for eid in transport.get("residual", [])}
        # The replay DAG also records routes in earlier journal formats.
        # Each premise is addressed by node and case index.
        proof_nodes = event.get("transport_certificate", {}).get("nodes", [])
        if proof_nodes:
            dest = proof_nodes[-1]
            for (eid, _), (parent, _) in zip(dest["claim"]["cases"], dest["from"]):
                sources[str(eid)] = proof_nodes[parent]["event_sha256"]
        for eid in certified if transport else _case_ids(claim):
            marks[eid] = {"status": "carried" if eid in carried else "checked",
                          "proof": fresh, "witness": str(event["witness"])}
            source = sources.get(eid)
            if eid not in carried and transport:
                source = source or transport.get("delta_event_sha256")
            if source:
                marks[eid]["source"] = source
    return label, marks


def read_scene(dbpath, branch=1, allowed=None, layout=None):
    """Read a consistent SQLite snapshot. Layout is an optional event-id → [x,y] map."""
    url = Path(dbpath).resolve(strict=True).as_uri() + "?mode=ro"
    branch = str(branch)
    allowed = None if allowed is None else {str(event) for event in allowed}
    positions = {}
    for event, pair in (layout or {}).items():
        if len(pair) != 2 or any(isinstance(n, bool) or not isinstance(n, (int, float))
                                 or abs(n) > 1e9 or not math.isfinite(n) for n in pair):
            raise ValueError("layout positions must be finite pairs within the chart bounds")
        positions[str(event)] = tuple(pair)
    with closing(sqlite3.connect(url, uri=True)) as db:
        db.execute("BEGIN")
        world = str(db.execute("SELECT world FROM identity").fetchone()[0])
        frames = []
        histories = {}
        view = None
        anchor = None
        anchors = {}
        marks = {}
        for origin, sequence, event in _lineage(db, branch):
            op = event["op"]
            if op in ("stage", "view"):
                view = event["proposal"]["current"] if op == "stage" else event["current"]
                label = "Staged cut" if op == "stage" else "Clock changed"
                marks = {}
                if op == "stage":
                    anchor = None
            elif view is None:
                continue
            elif op == "fork":
                # Branch-scoped checked receipts and pending questions are reissued.
                marks = {}
                label = "Forked cut"
            elif op == "open-witness":
                anchor = str(event["anchor"])
                anchors[event["hole"]] = anchor
                continue
            elif origin != branch:
                # The fork needs its inherited observation and declared anchors.
                # Parent receipts address the parent branch.
                continue
            elif op in ("ask-witness", "compose-witness", "witness-filled", "witness-stale",
                        "witness-blocked", "witness-transported"):
                if event.get("hole") in anchors:
                    anchor = anchors[event["hole"]]
                label, marks = _evidence(event)
            elif op == "regraft":
                label = "Regraft accepted"
            elif op == "refused":
                label = "Regraft refused (" + event["reason"] + ")"
            else:
                continue

            if origin != branch:
                continue
            root = str(view["history"])
            if root not in histories:
                row = db.execute("SELECT content FROM roots WHERE id=?", (root,)).fetchone()
                if row is None:
                    raise ValueError(f"missing history root {root}")
                histories[root] = json.loads(row[0])
            history = histories[root]
            ranks = {str(eid): str(rank) for eid, rank in view["ranks"]}
            members = {str(eid) for eid in view["members"]}
            admitted = {str(eid) for eid in view["cut"]}
            if allowed is not None:
                admitted &= allowed
            nodes = []
            for record in history["events"]:
                eid = str(record["id"])
                # A stable presentation coordinate for worlds without authored geometry.
                # Existing events keep their position when a history extends.
                if eid not in positions:
                    index = len(positions)
                    angle = index * math.pi * (3 - math.sqrt(5))
                    radius = math.sqrt(index) * 122
                    positions[eid] = (round(radius * math.cos(angle), 2),
                                      round(radius * math.sin(angle), 2))
                if eid not in admitted:
                    continue
                x, y = positions[eid]
                nodes.append({"id": eid, "site": str(record["site"]), "time": str(record["time"]),
                              "rank": ranks[eid], "member": eid in members, "x": x, "y": y,
                              "status": "observed", **marks.get(eid, {})})
            edges = [[str(a), str(b)] for a, b in history["edges"]
                     if str(a) in admitted and str(b) in admitted]
            frames.append({"label": label, "sequence": str(sequence), "root": root,
                           "level": str(view["level"]), "view": view["view"], "nodes": nodes,
                           "anchor": anchor if anchor in admitted else None, "edges": edges})
    if not frames:
        raise ValueError(f"branch {branch} has no staged spatial view")
    return {"world": world, "branch": branch, "frames": frames}


def render_page(scene):
    encoded = json.dumps(scene, ensure_ascii=True, separators=(",", ":")).replace("<", "\\u003c")
    return Path(__file__).with_name("spatial_view.html").read_text().replace('"__VAT_SCENE__"', encoded, 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path)
    parser.add_argument("--branch", default=1, type=int)
    parser.add_argument("--allow", help="comma-separated event IDs to include")
    parser.add_argument("--layout", type=Path, help="JSON map of event IDs to planar coordinates")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    allowed = None if args.allow is None else {e.strip() for e in args.allow.split(",") if e.strip()}
    layout = json.loads(args.layout.read_text()) if args.layout else None
    scene = read_scene(args.database, args.branch, allowed, layout)
    args.output.write_text(render_page(scene))


if __name__ == "__main__":
    main()
