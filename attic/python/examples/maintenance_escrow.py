"""Pay a repair or inspection quote against a changing maintenance panel."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from runtime.mesh import Mesh, local_member


SHIP, YARD = 10, 20
BRANCH, OFFER, GROUP = 1, 50, 7
HISTORY, INVENTORY = 100, 81
ANCHOR, WET, DRY, SHIFT = 11, 12, 13, 14
DEMAND = [YARD, 80, 6, 41, 1]
DEADLINE = 10
BALANCES = [[1, 12], [3, 0], [4, 0]]
QUOTES = [{"id": 17, "payee": 3, "amount": 5}, {"id": 23, "payee": 4, "amount": 8}]


def members(directory):
    return {w: local_member(w, Path(directory) / f"{w}.sqlite") for w in (SHIP, YARD)}


def terms():
    return dict(key=OFFER, branch=BRANCH, payer=1, floor=3, ceiling=8, deadline=DEADLINE,
                history=HISTORY, group=GROUP, anchor=ANCHOR, world=YARD, root=INVENTORY,
                quotes=QUOTES)


def issue(mesh, *, reservation=None):
    """Reserve at the owner before asking the yard for a quote."""
    _, root, method, arg, answer = DEMAND
    mesh.invoke(YARD, {"op": "publish", "root": root, "entries": [[method, arg, answer]]})
    mesh.invoke(YARD, {"op": "publish-witnesses", "root": INVENTORY, "candidates": [17, 23]})
    # Either plan satisfies the common intake and shift-change requirements.
    # A wet reading calls for the repair. A dry reading calls for inspection.
    cases = [(ANCHOR, [17, 23]), (WET, [17]), (DRY, [23]), (SHIFT, [17, 23])]
    events = [dict(id=0, time=0, site=0, group=0, demand=DEMAND)]
    events.extend(dict(id=case, time=i, site=case, group=GROUP, demand=DEMAND, accepts=options)
                  for i, (case, options) in enumerate(cases, 1))
    mesh.invoke(SHIP, {"op": "publish-history", "root": HISTORY, "events": events,
                       "edges": [[0, case] for case, _ in cases]})
    program = [
        {"ask": {"world": YARD, "root": root, "method": method, "arg": arg}},
        {"stage": {"history": HISTORY, "group": GROUP, "level": 4, "quantifier": "all",
                   "key": OFFER, "value": 0, "cite": [0]}},
        {"await-common": {"world": YARD, "root": INVENTORY, "anchor": ANCHOR, "cite": [],
                          "transport": {"add": [1, {"case": "id"}]}}},
        {"regraft": {"value": {"witness": 0}}},
    ]
    mesh.invoke(SHIP, {"op": "escrow-genesis", "balances": BALANCES})
    mesh.invoke(SHIP, {"op": "start", "branch": BRANCH, "program": program})
    mesh.invoke(SHIP, {"op": "grant", "branch": BRANCH, "key": OFFER})
    mesh.invoke(SHIP, {"op": "escrow-reserve", **(terms() if reservation is None else reservation)})
    mesh.advance(SHIP, BRANCH)
    mesh.advance(SHIP, BRANCH)


def join_cases(mesh, editor, cases):
    rank = {"event": "time"}
    for case in reversed(cases):
        rank = {"if": [{"eq": [{"event": "id"}, case]}, 1, rank]}
    clock = {"refoliate": {"target": BRANCH, "level": 4, "rank": rank, "cite": []}}
    mesh.invoke(SHIP, {"op": "start", "branch": editor, "program": [clock]})
    mesh.invoke(SHIP, {"op": "allow-observer", "branch": BRANCH, "editor": editor})
    mesh.advance(SHIP, editor)


def current_hole(mesh):
    return mesh.invoke(SHIP, {"op": "inspect", "branch": BRANCH})["holes"][0]


def run(directory, site="wet"):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    reading = {"wet": WET, "dry": DRY}[site]
    endpoints = members(directory)
    if any((directory / f"{world}.sqlite").exists() for world in endpoints):
        raise ValueError("maintenance demo needs fresh journals for both vats")
    with Mesh(endpoints) as mesh:
        issue(mesh)
        join_cases(mesh, 40, [ANCHOR, reading])
        filled = mesh.advance(SHIP, BRANCH)
        if filled["op"] != "witness-filled":
            raise ValueError(f"initial quote did not fill: {filled['op']}")
        first = current_hole(mesh)["fill"]

    with Mesh(endpoints) as mesh:
        join_cases(mesh, 41, [ANCHOR, reading, SHIFT])
        mesh.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE})
        ticket = mesh.send_witness(SHIP, BRANCH)
        request = mesh.invoke(SHIP, {"op": "inspect", "branch": BRANCH})["witness_pending"]["question"]
        repaired = mesh.receive_witness(ticket)
        if repaired["op"] != "witness-filled":
            raise ValueError(f"shift case did not fill: {repaired['op']}")
        carried = current_hole(mesh)["fill"]
    # Lose both processes after timely admission, before turning the authorization
    # into a payment. The current cut and live grant still govern redemption.
    with Mesh(endpoints) as mesh:
        mesh.invoke(SHIP, {"op": "escrow-clock", "now": DEADLINE + 1})
        result = mesh.advance(SHIP, BRANCH)
        if result["op"] != "regraft":
            raise ValueError(f"redemption failed: {result}")
        return dict(site=site, initially_proved=[r[0] for r in first["question"]["claim"]["cases"]],
                    asked_again=[r[0] for r in request["claim"]["cases"]],
                    proved_at_payment=[r[0] for r in carried["claim"]["cases"]],
                    proof=carried["event_sha256"], payment=result["target"]["escrow"],
                    ledger=mesh.invoke(SHIP, {"op": "escrow-ledger"}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", choices=("wet", "dry"), default="wet")
    parser.add_argument("--directory", type=Path, help="retain the two journals in a fresh directory")
    args = parser.parse_args()
    if args.directory is None:
        with TemporaryDirectory() as directory:
            result = run(directory, args.site)
    else:
        result = run(args.directory, args.site)
    pay = result["payment"]
    print(f"The {args.site} panel proved quote {pay['witness']} for cases {result['initially_proved']}.")
    print(f"After restart the yard proved {result['asked_again']}. "
          f"The joined receipt covers {result['proved_at_payment']}.")
    print(f"After the deadline, the ship redeemed its timely receipt, paid account {pay['payee']} "
          f"{pay['amount']} units and returned {pay['refund']} from escrow. "
          f"Accounted supply: {result['ledger']['total']}.")


if __name__ == "__main__":
    main()
