"""Read a portable resident telescope against its current bindings and issued rows."""

from calculus.notation import fields, nat, sequence
from . import json_words, language, membrane_channels, membrane_program


def _subject(store, program, observations, index, support, previous):
    if (previous is not None and previous["subjects"][index] is not None
            and all(observations[i] == previous["observations"][i] for i in support)):
        return previous["subjects"][index]

    # The worker takes a dense chronological environment. An absent row can
    # occupy a physical position here only if no operand can read that index.
    rows = [row if row is not None else [0] * 8 for row in observations]
    question = membrane_program.read_at(store, program, rows, index)
    return [question[k] for k in language.OPERANDS["ask"]]


def _offer(store, reading, route=None):
    fields(reading, ["subject", "offer"])
    subject = [nat(n) for n in sequence(reading["subject"], "logical read address", 4)]
    offer = membrane_channels.verify_offer(store, reading["offer"])
    question = offer["question"]
    if [question["method"], question["arg"]] != subject[2:]:
        raise ValueError("channel observation differs from its recorded method or argument")
    if route is not None and (question["world"], question["channel"]) != (route["world"], route["channel"]):
        raise ValueError("channel observation differs from its bound provider")
    return offer


def _observe(store, binding, reading, subject):
    """Return an entire statement or the reason its binder is still open."""
    if isinstance(binding, dict) and binding.keys() == {"held"}:
        if reading is not None:
            raise ValueError("an additional channel observation requires a live binding")
        held = binding["held"]
        offer = _offer(store, held)
        if offer["status"] != "present":
            raise ValueError("a held channel observation requires a present generation")
        if held["subject"] != subject:
            return None, dict(status="frozen-mismatch")
        return offer["row"], None

    binding = membrane_program.validate_binding(binding)
    if "live" in binding:
        if reading is None:
            return None, dict(status="awaiting-channel")
        offer = _offer(store, reading, binding["live"])
        if reading["subject"] != subject:
            return None, dict(status="awaiting-channel")
        if offer["status"] == "absent":
            return None, dict(status="absent", generation=offer["generation"])
        return offer["row"], None

    if reading is not None:
        raise ValueError("an additional channel observation requires a live binding")
    if "hole" in binding:
        return None, dict(status="hole", name=binding["hole"])
    row = binding["frozen"]
    if row[3] == store.world:
        historical = store.one("SELECT statement FROM answers WHERE intent=?", json_words.dumps(row[:3]))
        if historical != row:
            raise ValueError("frozen statement has no matching issuance at this custodian")
    if subject is None or not store.kernel.admits([*row[:3], *subject], row):
        return None, dict(status="frozen-mismatch")
    return row, None


def evaluate(store, program, bindings, reads, *, previous=None, changed_index=None):
    """Evaluate every independently supported binder, reporting the first obstruction.

    A previous view is a trusted local evaluation of this same immutable
    program. With changed_index, the caller certifies that only this slot's
    binding or offer changed directly. Imported images replay from scratch.
    """
    program = membrane_program.validate_program(program)
    count = len(program) - 1
    sequence(bindings, "membrane bindings", count)
    sequence(reads, "membrane channel observations", count)
    if changed_index is not None and nat(changed_index) >= count:
        raise ValueError("changed membrane slot out of range")
    if previous is not None and any(
        not isinstance(previous.get(k), list) or len(previous[k]) != count
        for k in ("subjects", "observations", "blockers")
    ):
        previous = None
    subjects, observations, blockers = [], [], []
    blocked = None
    for index, (binding, reading) in enumerate(zip(bindings, reads)):
        support = language.reads_at(program, index)
        missing = [i for i in support if observations[i] is None]
        subject = None if missing else _subject(store, program, observations, index, support, previous)
        if (previous is not None and changed_index is not None and index != changed_index
                and previous["subjects"][index] == subject):
            row, reason = previous["observations"][index], previous["blockers"][index]
        else:
            row, reason = _observe(store, binding, reading, subject)
        if missing:
            reason = dict(status="dependency", missing=missing)
        subjects.append(subject)
        observations.append(row)
        blockers.append(reason)
        if reason is not None and blocked is None:
            blocked = dict(reason, index=index)

    if blocked is not None:
        decision = blocked
    elif (previous is not None and previous["status"] == "ready"
          and all(observations[i] == previous["observations"][i] for i in language.reads_at(program, count))):
        # A put can explicitly cite more rows than its three operands inspect.
        # Its numbers still hold, but each citation must be the current ticket.
        decision = {k: previous[k] for k in ("status", "key", "version", "value")}
        decision["citations"] = [observations[i] for i in program[-1]["put"]["cite"]]
    else:
        decision = membrane_program.output(store, program, observations)
    return dict(decision, observations=observations, subjects=subjects, blockers=blockers)
