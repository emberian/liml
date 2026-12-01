"""Run two checked reductions of one request and let an independent query observe their order.

Run with python3 examples/generative_trace_choice.py. Set AGDA and CUBICAL_DIR
for the producing vat's Cubical Agda installation.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.generative_vats import ISSUE, REMOTE, RETURNED, SOURCE, open_scope
from examples.scoped_family import policy
from examples.scoped_operation import call, var
from runtime import json_words
from runtime.mesh import Mesh, local_member
from runtime.operation_program import OperationProgram

WORLD = 1
REPLY = 9
COMPONENTS = {"child": "trace-child", "destination": "destination", "callback": "callback"}


def request_source():
    frame = json_words.loads(SOURCE.read_text(encoding="utf-8"))
    # The key is (id id) (id captured-key). Reducing either immediate child
    # leaves the other redex available at the same address.
    identity = ["lam", "name", ["slot", 0]]
    function = ["app", ["arrow", "key", "key"], ["lam", ["pi", "name", "name"], ["slot", 0]], identity]
    argument = ["app", "key", identity, ["slot", 2]]
    frame["frame"]["key"] = ["app", "key", function, argument]
    return frame


def observer_source():
    signatures = {"child": (("Pair", "Nat", "Nat"), ("Pair", "Bool", "Nat")),
                  "destination": ("Nat", "Nat"), "callback": ("Nat", "Nat")}
    def read(alias):
        return call(alias, var("reply"), "result", {"return": {"pair": [True, var("result")]}})
    # Distinguish a real child 0 from an absent occurrence. Each successful
    # arm calls its own lexical query; its sibling is never evaluated.
    choose = {"if": [{"eq": [{"snd": var("site")}, 0]}, read("destination"), read("callback")]}
    body = call("child", {"pair": [0, 0]}, "site",
                {"if": [{"fst": var("site")}, choose, {"return": {"pair": [False, 0]}}]})
    program = OperationProgram.compile({"reply": "Nat"}, signatures, ("Pair", "Bool", "Nat"), body)
    return {"leaves": signatures, "programs": [["continuation", program.source()]]}


def bindings(selection, aliases):
    address = {k: selection[k] for k in ("world", "branch")}
    return [{"query": name, "generative": {**address, "selection": selection, "component": COMPONENTS[name]}}
            for name in aliases]


def premises(mesh, branch, observation):
    def resolve(reference):
        return mesh.invoke(WORLD, {"op": "resolve-environment-query", "branch": branch,
                                   "ticket": observation["ticket"], "reference": reference})
    derivation = resolve(observation["proof"])
    result = []
    for reference in derivation["premises"]:
        premise = resolve(reference)
        statement = resolve(premise["conclusion"])
        result.append({"query": statement["query"], "argument": statement["argument"],
                       "value": statement["value"], "proof": reference, "origin": premise["origin"]})
    return result


def run(directory):
    member = local_member(WORLD, directory / "trace-choice.sqlite")
    member["argv"].extend(["--kernel", str(native_worker())])
    native_worker("generativeFrameWorker")
    mesh_config = {WORLD: member}
    source, consumer = request_source(), observer_source()
    histories, offered, waiting = [], [], []
    with Mesh(mesh_config) as mesh:
        owner = open_scope(mesh, WORLD, 10, policy(*ISSUE, REMOTE, RETURNED))["ticket"]
        for which, order in enumerate(((0, 1), (1, 0))):
            history = mesh.invoke(WORLD, {"op": "publish-generative-source", "presentation": {
                "source": source, "steps": [{"occurrence": [child]} for child in order], "extension": [True]}})
            offer = mesh.invoke(WORLD, {"op": "issue-generative", "branch": 20 + which,
                                        "root": history["root"], "owner": owner})
            paused = mesh.invoke(WORLD, {"op": "start-environment-query", "branch": 30 + which,
                                         "source": consumer, "query": "continuation", "argument": REPLY,
                                         "cut": bindings(offer["selection"], ("child",))})
            assert paused["status"] == "pending"
            histories.append(history)
            offered.append(offer)
            waiting.append(paused)

    left, right = histories
    assert left["source"] == right["source"] and left["clock"] == right["clock"]
    assert left["steps"][0]["intermediate"] != right["steps"][0]["intermediate"]
    assert left["steps"][-1]["intermediate"] == right["steps"][-1]["intermediate"]
    assert left["image"] == right["image"] and offered[0]["offer"] == offered[1]["offer"]
    named = ("destination", "callback")
    assert [w["pending"] for w in waiting] == [[["continuation", REPLY], [name, REPLY]] for name in named]

    # Reopen the journals and mount every result projection on both branches.
    # The resident decides which one to request from its own saved binder.
    completed = []
    with Mesh(mesh_config) as mesh:
        bindings_to_compare = [{"world": WORLD, "branch": 20 + i, "selection": row["selection"]}
                               for i, row in enumerate(offered)]
        comparison = mesh.invoke(WORLD, {"op": "compare-generative-traces",
                                         "left": bindings_to_compare[0], "right": bindings_to_compare[1]})
        difference = comparison["first_difference"]
        assert (difference["component"], difference["argument"]) == ("trace-child", [0, 0])
        assert [difference[side]["value"] for side in ("left", "right")] == [[True, 0], [True, 1]]
        for which, (offer, paused) in enumerate(zip(offered, waiting)):
            chosen = mesh.invoke(WORLD, {"op": "select-generative", "branch": 20 + which,
                                         "ticket": offer["ticket"], "reply": REPLY})
            query = mesh.invoke(WORLD, {"op": "renew-environment-query", "branch": 30 + which,
                                        "ticket": paused["ticket"], "cut": bindings(chosen["selection"], COMPONENTS)})
            evidence = premises(mesh, 30 + which, query)
            assert query["status"] == "done" and query["reads"] == [["child", [0, 0]], [named[which], REPLY]]
            assert [p["query"] for p in evidence] == ["child", named[which]]
            assert evidence[0]["value"] == [True, which]
            assert query["value"] == [True, evidence[1]["value"]]
            completed.append({"schedule": [s["occurrence"] for s in histories[which]["steps"]],
                              "pending": paused["pending"], "native_receipt": chosen["result"],
                              "value": query["value"], "proof": query["proof"], "premises": evidence})
    assert completed[0]["native_receipt"] == completed[1]["native_receipt"] == [3, 10, 10, 9, 8, 8, 3]
    assert [row["value"] for row in completed] == [[True, 10], [True, 8]]
    return {"source_image": left["image"], "offer": offered[0]["offer"], "reply": REPLY,
            "common_residual": left["steps"][-1]["intermediate"], "first_difference": difference,
            "continuations": completed}


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        print(json_words.dumps(run(Path(tmp)), indent=2))
