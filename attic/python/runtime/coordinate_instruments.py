"""Pinned instrument readings addressed by the complete coordinate image and channel."""

from calculus.notation import fields, nat, sequence
from . import observed_run
from .json_words import dumps
from .language import decimal_text


def _image(words):
    return [nat(word) for word in sequence(words, "coordinate frame")]


def publish(store, req):
    source = "from_capsule" if "from_capsule" in req else "value"
    fields(req, ["op", "root", "frame", "channel", source])
    root = decimal_text(nat(req["root"]))
    content = dict(kind="measurement", frame=_image(req["frame"]), channel=nat(req["channel"]))
    if source == "from_capsule":
        ref = fields(req[source], ["branch", "field"])
        if ref["field"] != "value":
            raise ValueError("measurement source must name the capsule's terminal value")
        run = observed_run.capture(store, nat(ref["branch"]))
        content.update(run=run, value=observed_run.verify(store, run)["value"])
    else:
        content["value"] = nat(req["value"])
    previous = store.one("SELECT content FROM roots WHERE id=?", root)
    if previous is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, dumps(content)))
    elif previous != content:
        raise ValueError("immutable root already has different contents")
    return True


def _intent(caller, branch, slot):
    return dumps(["measurement", nat(caller), nat(branch), nat(slot)])


def recall(store, caller, branch, slot):
    return store.one("SELECT statement FROM answers WHERE intent=?", _intent(caller, branch, slot))


def answer(store, question):
    fields(question, ["caller", "branch", "slot", "world", "root", "channel", "frame"])
    intent = _intent(question["caller"], question["branch"], question["slot"])
    if nat(question["world"]) != store.world:
        raise ValueError("measurement question addressed to another instrument")
    root = decimal_text(nat(question["root"]))
    channel, frame = nat(question["channel"]), _image(question["frame"])
    previous = store.one("SELECT statement FROM answers WHERE intent=?", intent)
    if previous is not None:
        if previous["question"] != question:
            raise ValueError("measurement slot already names another question")
        return previous
    content = store.one("SELECT content FROM roots WHERE id=?", root)
    if content is None or content["kind"] != "measurement":
        raise ValueError("unknown instrument publication")
    if content["channel"] != channel or content["frame"] != frame:
        raise ValueError("publication is for a different coordinate frame or channel")
    reply = dict(question=question, value=content["value"])
    if "run" in content:
        reply["run"] = content["run"]
    store.db.execute("INSERT INTO answers VALUES (?,?)", (intent, dumps(reply)))
    return reply
