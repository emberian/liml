"""Persist the checked intermediate at each addressed source-key contraction."""
import json

from calculus.notation import fields, nat, sequence


CURSOR = "liml-key-cursor-v1"
TRACE = "liml-key-trace-v2"


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def numbers(values, name):
    return [nat(i) for i in sequence(values, name)]


def checkpoint(occurrence, intermediate):
    return {"occurrence": numbers(occurrence, "key occurrence"),
            "intermediate": numbers(intermediate, "intermediate term words")}


def parked(path):
    frame = load(path)
    if isinstance(frame, dict) and frame.get("format") == CURSOR:
        fields(frame, ("format", "source", "occurrence", "intermediate"))
        return frame["source"], [checkpoint(frame["occurrence"], frame["intermediate"])]
    if isinstance(frame, dict) and frame.get("format") == TRACE:
        fields(frame, ("format", "source", "steps"))
        steps = []
        for stop in sequence(frame["steps"], "key trace"):
            fields(stop, ("occurrence", "intermediate"))
            steps.append(checkpoint(stop["occurrence"], stop["intermediate"]))
        if not steps:
            raise ValueError("a parked key trace needs at least one contraction")
        return frame["source"], steps
    raise ValueError("unknown key cursor format")


def park(path, occurrence, options):
    from calculus.generative_source import park_frame
    source = load(path)
    site = numbers(occurrence, "key occurrence")
    residual = park_frame(source, site, **options)
    return {"format": CURSOR, "source": source, **checkpoint(site, residual)}


def advance(path, occurrence, options):
    from calculus.generative_source import advance_frame
    source, steps = parked(path)
    site = numbers(occurrence, "key occurrence")
    residual = advance_frame(source, steps, site, **options)
    return {"format": TRACE, "source": source, "steps": [*steps, checkpoint(site, residual)]}


def reopen(path, extension, regraft, options):
    from calculus.generative_source import resume_frame, resume_trace_frame
    source, steps = parked(path)
    target = None
    if regraft is not None:
        target = fields(load(regraft), ("spine", "declarations", "arguments", "values"))
    current = dict(extension=[bool(b) for b in extension], regraft=target, **options)
    if len(steps) == 1:
        stop = steps[0]
        return resume_frame(source, stop["occurrence"], stop["intermediate"], **current)
    return resume_trace_frame(source, steps, **current)


def merge(left_path, right_path, order, options):
    """Finish both independently saved contractions at their common authored ancestor."""
    from calculus.generative_source import merge_branches
    left_source, left = parked(left_path)
    right_source, right = parked(right_path)
    # JSON distinguishes boolean ports from numeric slots (Python equality does not).
    if json.dumps(left_source, sort_keys=True) != json.dumps(right_source, sort_keys=True):
        raise ValueError("the cursors have different source programs or capture worlds")
    shared = 0
    while shared < min(len(left), len(right)) and left[shared] == right[shared]:
        shared += 1
    if shared == min(len(left), len(right)):
        raise ValueError("each cursor must have advanced beyond their common history")
    after_left, after_right = merge_branches(left_source, left[:shared], left[shared:], right[shared:], **options)

    def complete(branch, suffix):
        return {"format": TRACE, "source": left_source, "steps": [*branch, *suffix]}

    if order == "both":
        return {"left-first": complete(left, after_left), "right-first": complete(right, after_right)}
    if order == "right-first":
        return complete(right, after_right)
    if order == "left-first":
        return complete(left, after_left)
    raise ValueError("unknown merge order")
