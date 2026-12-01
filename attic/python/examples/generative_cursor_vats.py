"""Park one key on its author, then let two Agda-free vats choose how to resume it.

Run with python3 examples/generative_cursor_vats.py. The author's Agda and
cubical-0.9 can be configured with AGDA and CUBICAL_DIR. Each receiver has a
separate journal and runs the shipped CakeML worker against its own grants.
"""

import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.generative_vats import GROWN, ISSUE, REMOTE, RETURNED, SOURCE, open_scope
from examples.scoped_family import policy
from runtime import json_words
from runtime.mesh import Mesh, local_member

AUTHOR, FIRST, SECOND = 1, 2, 3
FIRST_ROOT, SECOND_ROOT = 70, 71
SCOPE, CALLBACK = 10, 20
REPLY = 9


def run(directory):
    receivers = (FIRST, SECOND)
    members = {w: local_member(w, directory / f"{w}.sqlite") for w in (AUTHOR, *receivers)}
    kernel = str(native_worker())
    native_worker("generativeFrameWorker")
    receiver_path = os.pathsep.join(path for path in os.get_exec_path()
                                    if path and not shutil.which("agda", path=path))
    for world, member in members.items():
        member["argv"].extend(["--kernel", kernel])
        if world in receivers:
            member["argv"][:0] = ["/usr/bin/env", f"PATH={receiver_path}", f"AGDA={directory / 'missing-agda'}"]

    source = json_words.loads(SOURCE.read_text(encoding="utf-8"))
    park = {"op": "park-generative-cursor", "document": {"source": source, "occurrence": []}}
    with Mesh(members) as mesh:
        for world in receivers:
            try:
                mesh.invoke(world, park)
            except ValueError as error:
                if "requires an Agda compiler" not in str(error):
                    raise
            else:
                raise AssertionError("a receiving vat unexpectedly compiled the source")

        checkpoint = mesh.invoke(AUTHOR, park)
        origin = {"world": AUTHOR, "root": checkpoint["root"]}
        first = mesh.carry_generative_cursor(AUTHOR, checkpoint["root"], FIRST, FIRST_ROOT)
        second = mesh.carry_generative_cursor(FIRST, FIRST_ROOT, SECOND, SECOND_ROOT)
        assert first["origin"] == second["origin"] == origin
        assert first["checkpoint_digest"] == second["checkpoint_digest"]
        assert checkpoint["steps"][0]["intermediate"]

    # The second copy came from the first receiver. Both copies ask the original
    # author to check their chosen continuation after all three journals reopen.
    with Mesh(members) as mesh:
        owner = {w: open_scope(mesh, w, SCOPE, policy(*ISSUE, REMOTE, RETURNED))["ticket"]
                 for w in receivers}
        grown = json_words.loads(GROWN.read_text(encoding="utf-8"))
        grown["arguments"][0][2] = ["slot", 2]  # The lambda captures the earlier ticket, 4.
        preserved = mesh.resume_generative_cursor(FIRST, FIRST_ROOT, CALLBACK, owner[FIRST], [True])
        regrafted = mesh.resume_generative_cursor(SECOND, SECOND_ROOT, CALLBACK, owner[SECOND],
                                                  [True, False], regraft=grown, further=[{"occurrence": []}])
        receipts, traces = [], []
        for world, root, offer in ((FIRST, FIRST_ROOT, preserved), (SECOND, SECOND_ROOT, regrafted)):
            assert offer["status"] == "offered" and offer["result"] is None
            parent = offer["parent"]
            assert (parent["world"], parent["root"], parent["origin"]) == (world, root, origin)
            assert parent["checkpoint_digest"] == first["checkpoint_digest"]
            published = mesh.invoke(AUTHOR, {"op": "root-info", "root": offer["selection"]["publication"]})
            assert published["steps"][:len(checkpoint["steps"])] == checkpoint["steps"]
            traces.append([step["intermediate"] for step in published["steps"]])
            chosen = mesh.invoke(world, {"op": "select-generative", "branch": CALLBACK,
                                         "ticket": offer["ticket"], "reply": REPLY})
            assert chosen["status"] == "done" and not chosen["debts"]
            receipts.append(chosen["result"])
        assert [len(steps) for steps in traces] == [1, 2]
        assert traces[1][0] != traces[1][1]
        assert receipts == [[3, 10, 10, 9, 8, 8, 3], [3, 10, 10, 9, 8, 4, 5]]

    return {"parked_key": checkpoint["steps"], "fork_key_traces": traces, "custody_route": [AUTHOR, FIRST, SECOND],
            "reply": REPLY, "original_callback": receipts[0], "regrafted_callback": receipts[1]}


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        print(json_words.dumps(run(Path(tmp)), indent=2))
