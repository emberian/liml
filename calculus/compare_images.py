"""Find a shortest native capsule experiment that distinguishes two saved residents."""
import argparse
from collections import deque
from pathlib import Path

from .capsule import observation_words, program_words, run_capsule
from .check import load, result_json
from .clockview import validate_charts
from .methods import compile_family
from .notation import fields, nat, sequence
from runtime import json_words


def image(spec):
    fields(spec, ["program"], ["entry", "prefix"])
    program, prefix = spec["program"], spec.get("prefix", [])
    program_words(program)
    observation_words(prefix)
    return program, nat(spec.get("entry", 0)), prefix


def validate_action(action):
    fields(action, ["budget"], ["revised", "facts", "grants", "charts"])
    if "charts" in action:
        validate_charts(action["charts"])
    nat(action["budget"])
    observation_words(action.get("facts", []))
    for grant in sequence(action.get("grants", []), "grants"):
        nat(grant)
    if "revised" in action:
        program_words(action["revised"])


def move(saved, action, view, kernel):
    program, entry, prefix = saved
    revised = action.get("revised", program)
    result = run_capsule(program, revised, entry, prefix, action.get("facts", []),
                         action.get("grants", []), action["budget"], kernel=kernel, charts=action.get("charts"))
    receipt = {k: result[k] for k in ("status", "pc", "offset", "grant", "key", "value", "prefix")
               if k in result}
    if receipt["status"] not in ("bad", "edit", "stale"):
        saved = revised, entry, receipt["prefix"]
    if view == "outcome":
        receipt.pop("prefix", None)
    return saved, receipt


def compare(spec, *, kernel=None):
    fields(spec, ["left", "right", "actions", "depth"], ["view"])
    depth = nat(spec["depth"])
    actions = sequence(spec["actions"], "actions")
    view = spec.get("view", "receipt")
    if view not in ("receipt", "outcome"):
        raise ValueError("view must be receipt or outcome")
    for action in actions:
        validate_action(action)
    left, right = image(spec["left"]), image(spec["right"])
    # Reserve the same private method addresses for the whole experiment.
    # A later edit can widen a method without renumbering an earlier frame.
    sources = [left[0], right[0], *(a["revised"] for a in actions if "revised" in a)]
    tables, stride = compile_family(sources)
    revised = iter(tables[2:])
    actions = [dict(a, revised=next(revised)) if "revised" in a else a for a in actions]
    left = tables[0], left[1] * stride, left[2]
    right = tables[1], right[1] * stride, right[2]
    pending = deque([(left, right, [])])
    # Once current observations agree, future experiments depend only on the
    # two admitted images. Breadth-first order first visits each pair at its
    # minimum depth. Each move still calls the production CakeML checker.
    seen = {json_words.dumps((left, right), sort_keys=True)}
    while pending:
        left, right, history = pending.popleft()
        if len(history) == depth:
            continue
        for index, action in enumerate(actions):
            after_left, observed_left = move(left, action, view, kernel)
            after_right, observed_right = move(right, action, view, kernel)
            path = [*history, index]
            if observed_left != observed_right:
                return {"status": "distinguished", "actions": path,
                        "left": observed_left, "right": observed_right}
            key = json_words.dumps((after_left, after_right), sort_keys=True)
            if key not in seen:
                seen.add(key)
                pending.append((after_left, after_right, path))
    return {"status": "agree", "depth": depth, "view": view}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", type=Path)
    args = parser.parse_args()
    try:
        print(result_json(compare(load(args.experiment))))
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
