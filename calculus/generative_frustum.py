"""Decode the native branch checker's counterexamples and representative indices."""
from itertools import chain

from calculus.generative_frame import read_words


def compare_or_cull(kernel, paths, mode, *, cull, check_offer):
    images = []
    checked = {}
    for path in paths:
        words = tuple(read_words(path))
        if words not in checked:
            if words[:1] in ((6,), (7,)):
                if check_offer(kernel, list(words), []) == [0]:
                    return [0]
                checked[words] = words[5:]
            elif words[:1] in ((0,), (1,)):
                # Validate each complete neutral image separately so an extra
                # field in one file cannot become the next file's first word.
                if kernel.packet([6, 0, *words]) == [0]:
                    return [0]
                checked[words] = words
            else:
                return [0]
        images.append(checked[words])
    op = 8 if cull else 7
    count = [len(images)] if cull else []
    return kernel.packet([op, *mode, *count, *chain.from_iterable(images)])


def _fields(words, widths):
    result = []
    pos = 1
    for width in widths:
        if pos == len(words):
            raise ValueError("truncated native comparison result")
        end = pos + 1 + width * words[pos]
        if end > len(words):
            raise ValueError("truncated native comparison field")
        part = words[pos + 1:end]
        result.append(part if width == 1 else [part[j:j + width] for j in range(0, len(part), width)])
        pos = end
    if pos != len(words):
        raise ValueError("extra words after native comparison result")
    return result


def explain(result, *, cull, count):
    if cull and result[:1] == [12]:
        kept, representatives = _fields(result, (1, 1))
        if (len(representatives) == count and all(i < count for i in kept)
                and len(kept) == len(set(kept)) and set(representatives) == set(kept)):
            return {"kept": kept, "representatives": representatives}
    if not cull and result == [10]:
        return {"equivalent": True}
    if not cull and result[:1] == [11]:
        facts, events, left, right = _fields(result, (3, 3, 1, 1))
        return {"equivalent": False, "grants": facts, "events": events, "left": left, "right": right}
    raise ValueError("unexpected native comparison result")
