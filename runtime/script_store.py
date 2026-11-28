"""Journal native conversion-script quanta and hand their residual code to another vat."""
from calculus.notation import fields, nat, sequence
from calculus.script import execute, initial_checkpoint, receipt_words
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


def register(store, branch, descriptor, program, request, checkpoint, origin, completed=None, genesis=None):
    state = dict(kind="script", program=program, request=request, checkpoint=checkpoint,
                 origin=origin, revision=0, completed=completed)
    if genesis is not None:
        state["genesis"] = genesis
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


def live_length(archive):
    """Count ordinary caller frames, leaving the linked function's private pool outside scope."""
    added = 0
    while "genesis" in archive:
        added += len(archive["checkpoint"]["path"])
        archive = archive["genesis"]["live"]
    return added + len(archive["checkpoint"]["history"])


def execute_quantum(store, checkpoint, facts, budget, genesis):
    result = execute(checkpoint, facts, budget, kernel=store.kernel)
    if genesis is not None:
        from calculus.conversion_functions import mark_trace
        live = live_length(genesis["live"])
        seed_length = len(checkpoint["history"]) - len(checkpoint["path"])
        result = mark_trace(result, live, seed_length - live)
    return result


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
    execution = execute_quantum(store, state["checkpoint"], cut["facts"], budget, state.get("genesis"))
    result = dict(execution, op="run-script", revision=revision + 1, cut_version=cut["version"],
                  duplicate=False)
    quantum = dict(world=store.world, cut=cut, budget=budget, receipt=digest(receipt_words(execution)))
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
    if "genesis" in state:
        archive["genesis"] = state["genesis"]
    store.db.execute("INSERT INTO roots VALUES (?,?)", (root_key, packed(dict(kind="script", archive=archive))))
    store.event(branch, op="seal-script", root=root, revision=state["revision"])
    return archive


def replay(store, archive):
    if "genesis" in archive:
        from .function_store import replay_genesis
        program, request, checkpoint = replay_genesis(store, archive["genesis"])
        if packed((program, request)) != packed((archive["program"], archive["request"])):
            raise ValueError("script source differs from its linked function")
    else:
        checkpoint = initial_checkpoint(archive["program"], archive["request"])
    completed = None
    for quantum in sequence(archive["quanta"], "script quanta"):
        fields(quantum, ["world", "cut", "budget", "receipt"])
        nat(quantum["world"])
        cut = fields(quantum["cut"], ["version", "facts"])
        nat(cut["version"])
        if completed is not None:
            raise ValueError("archive contains a quantum after script completion")
        result = execute_quantum(store, checkpoint, cut["facts"], nat(quantum["budget"]), archive.get("genesis"))
        if digest(receipt_words(result)) != quantum["receipt"]:
            raise ValueError("script quantum does not reproduce its native receipt")
        checkpoint = result["checkpoint"]
        if result["status"] == "done":
            completed = result
    if packed(checkpoint) != packed(archive["checkpoint"]):
        raise ValueError("script checkpoint differs from native replay")
    return completed


def admit_archive(store, archive):
    fields(archive, ["world", "root", "branch", "program", "request", "quanta", "checkpoint"], ["genesis"])
    origin = {k: nat(archive[k]) for k in ("world", "root", "branch")}
    encoded = packed(archive)
    address = import_address(origin)
    if origin["world"] == store.world:
        root = store.one("SELECT content FROM roots WHERE id=?", address[1])
        if root is None or root["kind"] != "script" or packed(root["archive"]) != encoded:
            raise ValueError("archive differs from the local script publication")
    saved = store.db.execute("SELECT archive,completed FROM script_imports WHERE world=? AND root=?", address).fetchone()
    if saved is None:
        completed = replay(store, archive)
        store.db.execute("INSERT INTO script_imports VALUES (?,?,?,?)", (*address, encoded, packed(completed)))
    else:
        if saved[0] != encoded:
            raise ValueError("a different script image occupies the source pin")
        completed = json_words.loads(saved[1])
    return completed


def install(store, branch, req):
    fields(req, ["op", "branch", "archive"])
    archive = req["archive"]
    origin = {k: nat(archive[k]) for k in ("world", "root", "branch")}
    if origin["world"] == store.world:
        raise ValueError("script handoff requires another custodian")
    descriptor = dict(op=req["op"], origin=origin, archive=digest(archive))
    old = previous(store, branch, descriptor)
    if old is not None:
        return old
    completed = admit_archive(store, archive)
    return register(store, branch, descriptor, archive["program"], archive["request"], archive["checkpoint"],
                    origin, completed, genesis=archive.get("genesis"))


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
