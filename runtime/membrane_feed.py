"""The ordered changes a membrane committed at each of its local revisions."""
from calculus.notation import fields, nat
from . import json_words
from .capsule_store import packed
from .language import decimal_integer

SCHEMA = """
CREATE TABLE IF NOT EXISTS membrane_events (
  branch TEXT NOT NULL, revision INTEGER NOT NULL, event TEXT NOT NULL,
  PRIMARY KEY(branch,revision)
);
"""


def append(store, branch, revision, index, kind, previous_view, current_view):
    before, after = previous_view["observations"], current_view["observations"]
    changes = [dict(index=i, reading=row) for i, row in enumerate(after) if before[i] != row]
    event = dict(revision=revision, kind=kind, index=index, reading=after[index],
                 changes=changes, status=current_view["status"], value=current_view.get("value"))
    encoded = packed(event)
    # Old journals can be indexed lazily after newer revisions have already been written.
    existing = store.db.execute("SELECT event FROM membrane_events WHERE branch=? AND revision=?",
                                (branch, revision)).fetchone()
    if existing is None:
        store.db.execute("INSERT INTO membrane_events VALUES (?,?,?)", (branch, revision, encoded))
    elif existing[0] != encoded:
        raise ValueError("membrane event disagrees with its recorded transition")


def _slice(store, branch, after, through):
    return [json_words.loads(row[0]) for row in store.db.execute(
        "SELECT event FROM membrane_events WHERE branch=? AND revision>? AND revision<=? ORDER BY revision",
        (branch, after, through))]


def page(store, branch, state, req):
    fields(req, ["op", "branch", "after", "limit"])
    after, limit = nat(req["after"]), nat(req["limit"])
    head = state["revision"]
    if not limit or after > head:
        raise ValueError("membrane feed requires a positive limit and a cursor within the committed history")
    through = min(after + limit, head)
    events = _slice(store, branch, after, through)
    if len(events) != through - after:
        from .membrane_feed_replay import rebuild
        rebuild(store, branch, state)
        events = _slice(store, branch, after, through)
        if len(events) != through - after:
            raise ValueError("membrane feed could not recover the requested history")
    return dict(world=store.world, branch=decimal_integer(branch), after=after,
                through=through, head=head, events=events)
