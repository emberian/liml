"""Checked wire operations for private local installation and public section reads."""
from cake.word_worker import WordWorker


METHOD_CODES = {"slot": 0, "member": 1, "reading": 2, "origin": 3, "step": 4}


def open_worker():
    return WordWorker("sectionViewWorker", "SECTION_VIEW_WORKER", [39, 1])


def table(rows):
    words = [1, len(rows)]
    for name, code, origin, steps in rows:
        words.extend((name, code, int(origin is not None), origin or 0, len(steps)))
        for index, local_hop in steps:
            words.extend((index, local_hop))
    return words


def read(worker, words, method, argument):
    args = argument if method == "step" else (argument, 0)
    result = worker.exchange([*words, METHOD_CODES[method], *args])
    if method == "reading" and len(result) == 2 and result[0] == 1 and 0 <= result[1] <= 4:
        return result[1]
    if method == "member" and result in ([1, 0], [1, 1]):
        return bool(result[1])
    if method in ("slot", "origin", "step") and len(result) == 3 and result[0] == 1:
        if result[1] == 1 or result[1:] == [0, 0]:
            return bool(result[1]), result[2]
    raise RuntimeError("section view worker rejected a published observation")


def grant(worker, name, reading, selected, supports, origin, hops):
    """Private installation request. The worker releases only the granted aliases."""
    packet = [2, name, int(reading), int(selected), len(supports)]
    for bit, token, length in supports:
        packet.extend((int(bit), token, length))
    packet.extend((0, 0, 0) if origin is None else (1, *origin))
    packet.append(len(hops))
    for token, offset, index, label in hops:
        packet.extend((token, offset, index, label))
    reply = worker.exchange(packet)
    if len(reply) < 6 or reply[:2] != [1, name]:
        raise RuntimeError("section view worker rejected a private grant")
    code, present, label, count = reply[2:6]
    if (code > 4 or present not in (0, 1) or (not present and label != 0)
            or len(reply) != 6 + 2 * count):
        raise RuntimeError("invalid section view grant result")
    return [name, code, label if present else None,
            [[reply[i], reply[i + 1]] for i in range(6, len(reply), 2)]]
