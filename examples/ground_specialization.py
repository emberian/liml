"""Specialize one pre-issue template twice after disconnecting its source compiler.

Run with python3 examples/ground_specialization.py. Only the first vat uses
Agda. Each later process issues and receives through the shipped CakeML worker.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.generative_vats import open_scope, rejected
from examples.scoped_family import policy, set_cut
from runtime import json_words
from runtime.mesh import Mesh, local_member

AUTHOR, RECEIVER = 1, 2
SCOPE, ALIAS = 10, 70
SOURCE = Path(__file__).resolve().parents[1] / "calculus/examples/generative-source.json"

# The two target names both denote 40, but their tickets have different binders.
# Two source names will map to the second target name, and both source tickets
# to ticket 7. The first and last target ticket still need paying.
ROWS = [[0, 0, 40], [1, 0, 12], [0, 0, 40], [1, 0, 7], [1, 1, 8]]
MAP = [1, 1, 2, 2]
INITIAL = [[0, 40, 7], [0, 40, 12], [1, 40, 6], [1, 40, 11], [0, 40, 10], [0, 40, 11]]
EXTRA = [0, 40, 8]


def run(directory):
    members = {w: local_member(w, directory / f"ground-{w}.sqlite") for w in (AUTHOR, RECEIVER)}
    for member in members.values():
        member["argv"].extend(["--kernel", str(native_worker())])
    members[RECEIVER]["argv"][:0] = ["/usr/bin/env", f"AGDA={directory / 'no-compiler'}"]
    presentation = {"source": json_words.loads(SOURCE.read_text(encoding="utf-8"))}
    with Mesh(members) as mesh:
        source = mesh.invoke(AUTHOR, {"op": "publish-generative-source", "presentation": presentation})
        author = open_scope(mesh, AUTHOR, SCOPE, policy([0, 10, 4], [0, 20, 6]))["ticket"]
        freeze = {"op": "seal-ground-template", "publication": source["root"], "owner": author}
        rejected("every lexical ticket", lambda: mesh.invoke(AUTHOR, {**freeze, "grants": [[0, 10, 4]]}))
        rejected("do not pay the issue", lambda: mesh.invoke(AUTHOR, {"op": "issue-generative", "branch": 50,
                                                                      "root": source["root"], "owner": author}))
        sealed = mesh.invoke(AUTHOR, freeze)
        alias = mesh.carry_ground_template(AUTHOR, sealed["root"], RECEIVER, ALIAS)
        assert alias["origin"] == {"world": AUTHOR, "root": sealed["root"]}

    # This router has no path to the author, and its sole member lacks Agda.
    isolated = {RECEIVER: members[RECEIVER]}
    with Mesh(isolated) as mesh:
        rejected("Agda compiler", lambda: mesh.invoke(RECEIVER, {"op": "publish-generative-source",
                                                                "presentation": presentation}))
        poor = open_scope(mesh, RECEIVER, SCOPE, policy(*INITIAL))
        request = {"op": "specialize-ground-template", "root": ALIAS, "branch": 20, "rows": ROWS,
                   "map": MAP, "owner": poor["ticket"], "suffix": [False]}
        def quote(request):
            return mesh.invoke(RECEIVER, {**{k: v for k, v in request.items() if k != "branch"},
                                          "op": "quote-ground-specialization"})
        outstanding = quote(request)
        assert outstanding["debts"] == [EXTRA]
        rejected("do not pay the issue", lambda: mesh.invoke(RECEIVER, request))
        funded = policy(*INITIAL, EXTRA)
        owner = set_cut(mesh, RECEIVER, SCOPE, poor, funded, funded)
        request["owner"] = owner["ticket"]
        # Wrong ordinal for one of the two equal-valued names.
        rejected("target telescope or slot map",
                 lambda: mesh.invoke(RECEIVER, {**request, "map": [1, 1, 4, 2]}))
        first = mesh.invoke(RECEIVER, request)
        retry = mesh.invoke(RECEIVER, request)
        assert retry["ticket"] == first["ticket"] and retry["duplicate"]
        second = mesh.invoke(RECEIVER, {**request, "branch": 21, "suffix": [True]})
        assert first["selection"]["publication"] != second["selection"]["publication"]
        assert first["parent"] == second["parent"]
        assert quote(request)["debts"] == []
        assert outstanding["publication"] == first["selection"]["publication"]

        # Reseal before issue: this stage owns all three lexical tickets but
        # cannot yet send the older frame's permit to port 1.
        stage_owner = open_scope(mesh, RECEIVER, 11, policy([0, 40, 7], [0, 40, 8], [0, 40, 12]))["ticket"]
        stage = {**request, "owner": stage_owner}
        assert quote(stage)["debts"] == [[1, 40, 6]]
        first_stage = mesh.invoke(RECEIVER, {**{k: v for k, v in stage.items() if k != "branch"},
                                              "op": "regraft-ground-template"})
        target = [[0, 0, 101], [1, 0, 8], [1, 1, 7], [0, 0, 88], [1, 0, 12]]
        final_owner = open_scope(mesh, RECEIVER, 12, policy([0, 101, 7], [0, 101, 8],
                                                             [0, 88, 12], [0, 101, 11]))["ticket"]
        staged = mesh.invoke(RECEIVER, {**request, "rows": target, "root": first_stage["root"], "branch": 22,
                                         "owner": final_owner, "map": [3, 2, 4, 0, 1], "suffix": [True]})
        direct = mesh.invoke(RECEIVER, {**request, "rows": target, "branch": 23, "owner": final_owner,
                                         "map": [2, 2, 4, 4], "suffix": [False, True]})
        assert staged["offer"] == direct["offer"] and staged["parent"] != direct["parent"]

    # Both branches deliver through the ordinary service after another restart.
    with Mesh(isolated) as mesh:
        completed = [mesh.invoke(RECEIVER, {"op": "select-generative", "branch": branch,
                                             "ticket": head["ticket"], "reply": 11})
                     for branch, head in ((20, first), (21, second))]
        outputs = [head["result"] for head in completed]
        assert outputs == [[3, 40, 40, 11, 10, 10, 5], [3, 40, 40, 11, 11, 11, 7]]
        for branch, outcome, suffix in zip((20, 21), completed, ([False], [True])):
            explanation = mesh.invoke(RECEIVER, {"op": "explain-generative", "branch": branch,
                                                  "ticket": outcome["ticket"]})
            item = explanation["publication"]
            assert item["ground"]["template"]["root"] == sealed["root"]
            assert item["clock"] == [True] + suffix and item["ground"]["map"] == MAP
        composed = [mesh.invoke(RECEIVER, {"op": "select-generative", "branch": branch,
                                            "ticket": head["ticket"], "reply": 11})["result"]
                    for branch, head in ((22, staged), (23, direct))]
        assert composed[0] == composed[1] == [3, 101, 101, 11, 11, 11, 13]
        set_cut(mesh, RECEIVER, SCOPE, owner, policy(*INITIAL), policy(*INITIAL))
        expired = mesh.invoke(RECEIVER, {"op": "generative-info", "branch": 20})
        assert expired["status"] == "authority-changed"
    return {"author": AUTHOR, "offline_receiver": RECEIVER, "rows": ROWS,
            "map": MAP, "initial_debts": outstanding["debts"], "reply": 11,
            "deliveries": outputs, "staged_and_direct": composed, "after_recut": expired["status"]}


if __name__ == "__main__":
    with TemporaryDirectory() as temporary:
        print(json_words.dumps(run(Path(temporary)), indent=2))
