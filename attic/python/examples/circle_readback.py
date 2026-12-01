"""Carry two receiving tickets back to a saved fiber and run an observer at the current cut."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from calculus.circle_readback import readback
from examples.circle_transport import result
from runtime import json_words


def run():
    old = result("suspend", "frame", case="old", input=19, path=[3, -1], cut=2)
    grown = result("reframe", "frame", frame=old, case="grown", cut=2)

    # var 0 is the signed ticket's tag. Under let, var 1 reads that same
    # tag after checking the current cut's ground fact.
    fact = [13, 50, 88]
    sign = {"let": [{"known": fact}, {"var": 1}]}

    def at(frame, receiving, ticket, *, observer=None, facts=()):
        doc = {"op": "circle-readback", "frame": frame, "case": receiving,
               "cut": 2, "ticket": ticket}
        if observer is not None:
            doc["observer"] = observer
        judged = readback(doc, facts=list(facts))
        if not judged["accepted"]:
            raise ValueError("native worker rejected a valid readback")
        return judged

    positive = at(old, "grown", 31, observer=sign, facts=[fact])
    crossing = at(old, "grown", -2, observer=sign, facts=[fact])
    if (positive["unturned"], positive["restored"], crossing["unturned"], crossing["restored"]) != (33, 35, 0, 2):
        raise ValueError("readback did not transport the receiving ticket across both fiber actions")

    positive_sign = positive["observer"]
    crossing_sign = crossing["observer"]
    for observed, expected in ((positive_sign, (0, 0)), (crossing_sign, (1, 0))):
        if not observed["accepted"] or (observed["receiving"]["value"], observed["restored"]["value"]) != expected:
            raise ValueError("the signed-ticket observer returned the wrong pair")

    # Read the crossing back through the old fiber, then all the way to the
    # grown one. A direct read within the grown fiber must return the same ticket.
    via_old = at(grown, "old", crossing["restored"])
    direct = at(grown, "grown", -2)
    if via_old["restored"] != direct["restored"] or direct["restored"] != -2:
        raise ValueError("two readbacks through the intermediate fiber changed the ticket")

    revoked = at(old, "grown", -2, observer=sign)
    revoked_sign = revoked["observer"]
    if (revoked["restored"] != crossing["restored"] or revoked_sign["accepted"]
            or revoked_sign["receiving"]["accepted"] or revoked_sign["restored"]["accepted"]):
        raise ValueError("the observer's missing fact was mishandled")

    return {
        "saved": old, "path_degree": result("degree", "degree", path=old["path"]),
        "receiving_to_old": [
            {"receiving": ticket, "unturned": judged["unturned"], "restored": judged["restored"],
             "observer": judged["observer"]}
            for ticket, judged in ((31, positive), (-2, crossing))],
        "return_to_grown": {"via_old": via_old["restored"], "direct": direct["restored"]},
        "without_observer_fact": {"restored": revoked["restored"], "observer": revoked_sign},
    }


if __name__ == "__main__":
    print(json_words.dumps(run(), indent=2))
