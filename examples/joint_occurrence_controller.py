"""Reopen a joined survey and check three continuations on its renumbered route."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.replay import native_worker
from examples.scoped_itinerary import PORT
from examples.scoped_observation import prepare
from examples.scoped_observation_join import assemble, parents
from examples.scoped_operation import var
from runtime import json_words
from runtime.joint_occurrence_controller import JoinedOccurrences
from runtime.language import NativeKernel
from runtime.resident import Store


def continuations(opened):
    survey = {"axis": 1, "default": 1, "cases": []}
    watch = {"axis": 0, "default": 1, "cases": [[0, 0]]}
    follow = {"axis": 0, "default": 0, "cases": [[0, 1]]}
    report_route = {"return": {"if": [{"eq": [var("control"), 1]}, var("candidate"), 0]}}
    menus = {
        "watch": {"start": 0, "states": [[watch], [survey]]},
        "survey": {"start": 0, "states": [[follow], [survey]]},
        "route": {"start": 0, "states": [[follow], []],
                  "stops": {"old": report_route, "new": report_route}},
    }
    results = {}
    for name, menu in menus.items():
        controller = opened.controller(menu, old_position=0, new_position=0)
        result = controller.analyze()
        controller.verify(result)
        results[name] = result
    return results


def run(directory):
    arrival = prepare(directory)
    joined = assemble(directory, arrival["ticket"], parents(directory, arrival))
    store = Store(directory / f"{PORT}.sqlite", PORT, NativeKernel(native_worker()))
    try:
        return continuations(JoinedOccurrences(store, joined))
    finally:
        store.close()


if __name__ == "__main__":
    with TemporaryDirectory() as path:
        print(json_words.dumps(run(Path(path)), indent=2))
