"""Capture resident-emitted address programs and evaluate them over selected receipts."""

from calculus.notation import fields, nat, sequence
from . import json_words, language


def _instructions(program):
    instructions = language._compile(program, {})
    if (not instructions or instructions[-1].kind != "put" or
            any(step.kind != "ask" for step in instructions[:-1])):
        raise ValueError("a membrane program requires zero or more asks and a final put")
    if any(operand.params for step in instructions for operand in step.args.values()):
        raise ValueError("a membrane program has an unbound parameter")
    return instructions


def validate_program(program):
    """A membrane closes over data at emission and asks for rows when opened."""
    return [step.source() for step in _instructions(program)]


def program_with_support(program):
    """Check the source once and return the operand read indices for every turn."""
    instructions = _instructions(program)
    return ([step.source() for step in instructions],
            [sorted(step.reads()) for step in instructions])


def read_at(store, program, rows, index):
    """Evaluate the next subject in the lexical environment this opening actually built."""
    program = validate_program(program)
    if nat(index) >= len(program) - 1:
        raise ValueError("membrane read index out of range")
    question = language.plan(program, rows, index, {}, store.kernel)
    return {name: question[name] for name in language.OPERANDS["ask"]}


def output(store, program, rows):
    """Project the final put as a proposal, including its full cited statements."""
    program = validate_program(program)
    step = language.plan(program, rows, len(program) - 1, {}, store.kernel)
    return dict(status="ready", key=step["key"], version=step["version"], value=step["value"],
                citations=[list(rows[index]) for index in step["cite"]])


def validate_binding(binding):
    """Validate a published face. Its frozen row records all eight historical fields."""
    if isinstance(binding, dict) and binding.keys() == {"frozen"}:
        return {"frozen": [nat(word) for word in sequence(binding["frozen"], "frozen row", 8)]}
    if isinstance(binding, dict) and binding.keys() == {"live"}:
        route = fields(binding["live"], ["world", "channel"])
        return {"live": {name: nat(route[name]) for name in ("world", "channel")}}
    if isinstance(binding, dict) and binding.keys() == {"hole"}:
        name = binding["hole"]
        if isinstance(name, str) and name.strip():
            return {"hole": name}
    raise ValueError("a membrane binding requires a frozen row, live route, or named hole")


def _capture_binding(binding, citations):
    if isinstance(binding, dict) and binding.keys() == {"freeze"}:
        index = nat(binding["freeze"])
        if index not in citations:
            raise ValueError("frozen row was not cited by the emitter")
        return validate_binding({"frozen": citations[index]})
    if isinstance(binding, dict) and "frozen" in binding:
        raise ValueError("a publication must freeze a cited emitter index")
    return validate_binding(binding)


def capture(store, branch, req):
    """Publish source from the local emitter journal under an immutable vat root."""
    fields(req, ["op", "branch", "root"], ["bindings"])
    source_branch = nat(req["branch"])
    root = nat(req["root"])
    if req["op"] != "publish-membrane" or branch != language.decimal_text(source_branch):
        raise ValueError("expected publication at the named emitter")
    state = store.state(branch)
    emission = state.get("emission")
    if state.get("kind") is not None or not emission or emission.get("op") != "emit":
        raise ValueError("membrane capture requires an emitted ordinary resident form")
    pc = state["pc"] - 1
    # A post-emission fork copies its parent's emission. An exact journal entry
    # identifies the branch that ran emit, including its actual captured form.
    event = json_words.dumps(dict(pc=pc, **emission), sort_keys=True)
    if store.db.execute("SELECT 1 FROM journal WHERE branch=? AND event=? LIMIT 1",
                        (branch, event)).fetchone() is None:
        raise ValueError("named branch did not emit this form")
    citations = dict(zip(state["program"][pc]["emit"]["cite"], emission["citations"], strict=True))
    form = emission["form"]
    program = validate_program(form["program"])
    if "membrane" in form:
        policy = form["membrane"]
        if "bindings" in req:
            requested = json_words.dumps(req["bindings"], sort_keys=True)
            if requested != json_words.dumps(policy, sort_keys=True):
                raise ValueError("requested bindings differ from the emitted membrane")
    elif "bindings" in req:
        policy = req["bindings"]
    else:
        raise ValueError("this emitter did not supply a membrane policy")
    bindings = [_capture_binding(face, citations)
                for face in sequence(policy, "membrane bindings", len(program) - 1)]
    source = dict(world=store.world, branch=source_branch, root=root)
    content = dict(kind="membrane-source", source=source, program=program, bindings=bindings)
    root_id = language.decimal_text(root)
    previous = store.one("SELECT content FROM roots WHERE id=?", root_id)
    if previous is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root_id, json_words.dumps(content)))
    elif previous != content:
        raise ValueError("immutable root already has different contents")
    return True
