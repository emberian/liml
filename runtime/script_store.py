"""Journal native conversion-script quanta and hand their residual code to another vat."""
from calculus.notation import fields, nat, sequence
from calculus.script import execute, initial_checkpoint
from . import growing_requests as growth, json_words
from .capsule_store import digest, packed
from .conversion_store import previous
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS script_runs (
  branch TEXT NOT NULL, revision TEXT NOT NULL, quantum TEXT NOT NULL, outcome TEXT NOT NULL,
  PRIMARY KEY(branch,revision)
);
CREATE TABLE IF NOT EXISTS script_imports (
  world TEXT NOT NULL, root TEXT NOT NULL, archive TEXT NOT NULL, completed TEXT NOT NULL,
  PRIMARY KEY(world,root)
);
"""


def register(store, branch, descriptor, program, request, checkpoint, origin, completed=None):
    state = dict(kind="script", program=program, request=request, checkpoint=checkpoint,
                 origin=origin, revision=0, completed=completed)
    status = "started" if origin is None else "installed"
    result = dict(op=descriptor["op"], status=status, revision=0, origin=origin, duplicate=False)
    store.new_branch(branch, state)
    store.event(branch, op=descriptor["op"], registration=descriptor, result=result)
    return result


def start(store, branch, req):
    fields(req, ["op", "branch", "program", "request"])
    descriptor = dict(op=req["op"], program=digest(req["program"]), request=digest(req["request"]))
    old = previous(store, branch, descriptor)
    if old is not None:
        return old
    checkpoint = initial_checkpoint(req["program"], req["request"])
    return register(store, branch, descriptor, req["program"], req["request"], checkpoint, None)


def native_receipt(execution):
    # The chronological view and projected words are display fields derived from the checkpoint.
    return digest([execution[key] for key in ("status", "remaining_fuel", "detail", "checkpoint")])


def run(store, branch, state, revision, budget):
    revision_key = decimal_text(nat(revision))
    budget = nat(budget)
    if revision != state["revision"]:
        old = store.db.execute("SELECT quantum,outcome FROM script_runs WHERE branch=? AND revision=?",
                               (branch, revision_key)).fetchone()
        if old and json_words.loads(old[0])["budget"] == budget:
            return dict(json_words.loads(old[1]), duplicate=True)
        raise ValueError("script revision does not match this run")
    if state["completed"] is not None:
        raise ValueError("script is complete")
    cut = growth.current_cut(store)
    execution = execute(state["checkpoint"], cut["facts"], budget, kernel=store.kernel)
    result = dict(execution, op="run-script", revision=revision + 1, cut_version=cut["version"],
                  duplicate=False)
    quantum = dict(world=store.world, cut=cut, budget=budget, receipt=native_receipt(execution))
    store.db.execute("INSERT INTO script_runs VALUES (?,?,?,?)",
                     (branch, revision_key, packed(quantum), packed(result)))
    state.update(revision=result["revision"], checkpoint=execution["checkpoint"])
    if execution["status"] == "done":
        state["completed"] = execution
    store.save(branch, state)
    store.event(branch, op="run-script", revision=result["revision"], cut_version=cut["version"],
                budget=budget, status=result["status"], receipt=quantum["receipt"])
    return result


def import_address(origin):
    return decimal_text(origin["world"]), decimal_text(origin["root"])


def seal(store, branch, state, root):
    root_key = decimal_text(nat(root))
    branch_id = decimal_integer(branch)
    published = store.one("SELECT content FROM roots WHERE id=?", root_key)
    if published is not None:
        if published["kind"] == "script" and published["archive"]["branch"] == branch_id:
            return published["archive"]
        raise ValueError("immutable root already has different contents")
    quanta = []
    if state["origin"] is not None:
        imported = store.one("SELECT archive FROM script_imports WHERE world=? AND root=?",
                             *import_address(state["origin"]))
        quanta.extend(imported["quanta"])
    rows = store.db.execute("SELECT quantum FROM script_runs WHERE branch=? ORDER BY rowid", (branch,))
    quanta.extend(json_words.loads(row[0]) for row in rows)
    archive = dict(world=store.world, root=root, branch=branch_id, quanta=quanta,
                   program=state["program"], request=state["request"], checkpoint=state["checkpoint"])
    store.db.execute("INSERT INTO roots VALUES (?,?)", (root_key, packed(dict(kind="script", archive=archive))))
    store.event(branch, op="seal-script", root=root, revision=state["revision"])
    return archive


def replay(store, archive):
    checkpoint = initial_checkpoint(archive["program"], archive["request"])
    completed = None
    for quantum in sequence(archive["quanta"], "script quanta"):
        fields(quantum, ["world", "cut", "budget", "receipt"])
        nat(quantum["world"])
        cut = fields(quantum["cut"], ["version", "facts"])
        nat(cut["version"])
        if completed is not None:
            raise ValueError("archive contains a quantum after script completion")
        result = execute(checkpoint, cut["facts"], nat(quantum["budget"]), kernel=store.kernel)
        if native_receipt(result) != quantum["receipt"]:
            raise ValueError("script quantum does not reproduce its native receipt")
        checkpoint = result["checkpoint"]
        if result["status"] == "done":
            completed = result
    if packed(checkpoint) != packed(archive["checkpoint"]):
        raise ValueError("script checkpoint differs from native replay")
    return completed


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"])
    archive = fields(req["archive"], ["world", "root", "branch", "program", "request", "quanta", "checkpoint"])
    origin = {k: nat(archive[k]) for k in ("world", "root", "branch")}
    if origin["world"] == store.world:
        raise ValueError("script handoff requires another custodian")
    descriptor = dict(op=req["op"], origin=origin, archive=digest(archive))
    old = previous(store, branch, descriptor)
    if old is not None:
        return old
    encoded = packed(archive)
    address = import_address(origin)
    saved = store.db.execute("SELECT archive,completed FROM script_imports WHERE world=? AND root=?", address).fetchone()
    if saved is None:
        completed = replay(store, archive)
        store.db.execute("INSERT INTO script_imports VALUES (?,?,?,?)", (*address, encoded, packed(completed)))
    else:
        if saved[0] != encoded:
            raise ValueError("a different script image occupies the source pin")
        completed = json_words.loads(saved[1])
    return register(store, branch, descriptor, archive["program"], archive["request"], archive["checkpoint"],
                    origin, completed)


def handle(store, branch, state, req):
    op = req["op"]
    if op == "output":
        return state["completed"]
    if op == "seal-script":
        fields(req, ["op", "branch", "root"])
        return seal(store, branch, state, req["root"])
    if op == "run-script":
        fields(req, ["op", "branch", "revision", "budget"])
        return run(store, branch, state, req["revision"], req["budget"])
    if op == "tick":
        fields(req, ["op", "branch"], ["budget"])
        if state["completed"] is not None:
            return dict(state["completed"], op="run-script", revision=state["revision"], duplicate=True)
        return run(store, branch, state, state["revision"], req.get("budget", 1))
    raise ValueError("unknown script operation")
