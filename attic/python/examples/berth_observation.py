"""Read a freight quote from a parked, ambiguous berth reservation."""
import argparse
from functools import partial
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.check import load
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh

FREIGHT, ESCROW, PORT = 1, 2, 3
SOURCE, PARENT, STANDARD, EXPANDED = 10, 20, 21, 22
ARCHIVE, DISPATCH, ZONE = 70, 80, 7
QUOTE, BERTH = 101, 102
OFFER = [13, 0, 1, 3, 100, 101]
WARRANTS = [[0, 13, 100], [1, 13, 101]]
# Each swap exchanges the low-bit tags of the two endpoint reply tickets.
REPLIES = [[2, 13, 201], [3, 13, 200], [2, 13, 200], [3, 13, 201],
           [2, 13, 203], [3, 13, 202]]
# The carried callback produces a source berth label on success. Standard
# berths cost twelve units, the bonded berth costs eighteen. A denied return
# has no quote. An observer can still report two compatible berth labels.
PRICE = {"if": [{"field": [0, 0]}, {"const": 1},
                {"lookup": {"input": {"field": [0, 9]}, "table": [[200, 12], [201, 12], [203, 18]]}},
                "fail"]}


def invoke_owner(mesh, op, **args):
    return mesh.invoke(ESCROW, dict(op=op, **args))


def run(directory):
    directory.mkdir(parents=True, exist_ok=True)
    worlds = (FREIGHT, ESCROW, PORT)
    if any((directory / f"{w}.sqlite").exists() for w in worlds):
        raise ValueError("choose a directory with fresh vat journals")
    request = load(ROOT / "calculus/examples/capture-conversion.json")
    observations = []
    cases = [(STANDARD, [200, 201]), (EXPANDED, [200, 201, 202])]
    facts = WARRANTS + REPLIES
    with Mesh(members(directory, worlds)) as mesh:
        owner = partial(invoke_owner, mesh)

        for vat in (FREIGHT, ESCROW):
            mesh.invoke(vat, {"op": "growth-cut", "version": 0, "facts": facts})
        mesh.invoke(FREIGHT, {"op": "start-conversion", "branch": SOURCE,
                              "request": request["request"], "count": request["count"]})
        mesh.invoke(FREIGHT, {"op": "publish-conversion-replies", "root": DISPATCH,
                              "replies": [{"offer": OFFER, "reply": 201}]})
        mesh.carry_conversion(FREIGHT, SOURCE, ARCHIVE, ESCROW, PARENT,
                              reply_provider={"world": FREIGHT, "root": DISPATCH})
        mesh.send_conversion_reply(ESCROW, PARENT)
        parent = owner("inspect", branch=PARENT)
        owner("publish-coordinate-observer", root=QUOTE, observer=PRICE)
        owner("publish-coordinate-observer", root=BERTH, observer={"field": [1, 0]})
        for branch, domain in cases:
            chart = expect(owner("start-coordinate", branch=branch, conversion=PARENT, scope=31,
                                 domain=domain, readouts=[{"name": ZONE, "program": {"const": 47}}],
                                 instruments=[{"channel": ZONE, "world": PORT, "root": branch}]), "sealed")
            mesh.invoke(PORT, {"op": "publish-measurement", "root": branch, "frame": chart["frame"],
                               "channel": ZONE, "value": 47})
            observations.append([4 + ZONE, chart["coordinate_key"], 47])
            owner("attach-coordinate-observer", branch=branch, root=QUOTE)
            owner("attach-coordinate-observer", branch=branch, root=BERTH)
        owner("growth-cut", version=1, facts=facts + observations)
        for branch, domain in cases:
            expect(mesh.receive_measurement(mesh.send_measurement(ESCROW, branch)),
                   "ambiguous", candidates=domain, discriminators=[])

    # The owner now reopens alone. Only its retained port reports, immutable
    # observer roots, archived conversion and current cut are available.
    with Mesh(members(directory, (ESCROW,))) as mesh:
        owner = partial(invoke_owner, mesh)

        def read(branch, root, status, **expected):
            answer = expect(owner("observe-coordinate", branch=branch, root=root), status, **expected)
            if answer["attachment"]["root"] != root or answer["reports"][0]["world"] != PORT:
                raise ValueError("lost the attached observer or its originating port report")
            return answer

        before = {b: owner("inspect", branch=b) for b, _ in cases}
        if before[STANDARD]["source"] != before[EXPANDED]["source"]:
            raise ValueError("the two charts must reopen the same issued dispatch")
        if any(state["completed"] is not None for state in before.values()):
            raise ValueError("a quote requires a still-parked reservation in this example")
        common = read(STANDARD, QUOTE, "common", value=12)
        berth = read(STANDARD, BERTH, "conflict", witnesses=[{"candidate": 200, "value": 200},
                                                             {"candidate": 201, "value": 201}])
        grown = read(EXPANDED, QUOTE, "conflict", witnesses=[{"candidate": 200, "value": 12},
                                                             {"candidate": 202, "value": 18}])
        # Withdraw the standard berth 201 destination reply. It remains a
        # possible answer; the archived callback can no longer quote it.
        owner("growth-cut", version=2, facts=[f for f in facts if f != [3, 13, 201]] + observations)
        revoked = read(STANDARD, QUOTE, "conflict", witnesses=[{"candidate": 200, "value": 12},
                                                               {"candidate": 201, "value": None}])
        owner("growth-cut", version=3, facts=facts + observations[1:])
        read(STANDARD, QUOTE, "missing-facts", missing_facts=[observations[0]])
        if (parent != owner("inspect", branch=PARENT) or
                any(before[b] != owner("inspect", branch=b) for b, _ in cases)):
            raise ValueError("observing advanced a reservation or its original dispatch")
    return {"standard_quote": common["value"], "compatible_berths": berth["witnesses"],
            "expanded_quote": grown["witnesses"], "revoked_berth_quote": revoked["witnesses"],
            "revoked_port_report": "missing-facts"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, help="retain the vat journals in a fresh directory")
    args = parser.parse_args()
    if args.directory:
        result = run(args.directory)
    else:
        with TemporaryDirectory() as tmp:
            result = run(Path(tmp))
    print(json_words.dumps(result, indent=2))
