"""Word protocol for the standalone HOL-translated finite chart safety checker."""
from cake.word_worker import WordWorker


def _nat(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a natural-number word")
    return value


def _bit(value):
    if type(value) not in (bool, int) or value not in (0, 1):
        raise ValueError("expected a consent or safety bit")
    return int(value)


def _items(value):
    if not isinstance(value, (list, tuple)):
        raise ValueError("expected a finite list")
    return value


def _fields(value, count):
    if len(_items(value)) != count:
        raise ValueError(f"expected {count} fields")
    return value


def _write_nats(out, values):
    out.append(len(_items(values)))
    out.extend(_nat(value) for value in values)


def _game(op, states, charts):
    words = [op, len(_items(states))]
    for node in states:
        kind, safe, actions = _fields(node, 3)
        words.extend((_nat(kind), _bit(safe), len(_items(actions))))
        for action in actions:
            consent, targets = _fields(action, 2)
            words.append(_bit(consent))
            _write_nats(words, targets)
    words.append(len(_items(charts)))
    for chart in charts:
        words.append(len(_items(chart)))
        for edge in chart:
            source, target, permutation = _fields(edge, 3)
            words.extend((_nat(source), _nat(target)))
            _write_nats(words, permutation)
    return words


def _write_certificate(words, result):
    if not isinstance(result, dict) or not {"winning", "policy", "ranks"} <= result.keys():
        raise ValueError("certificate requires winning, policy and ranks")
    _write_nats(words, result["winning"])
    for name in ("policy", "ranks"):
        rows = _items(result[name])
        words.append(len(rows))
        for row in rows:
            key, value = _fields(row, 2)
            words.extend((_nat(key), _nat(value)))


def _read_certificate(reply):
    if not reply:
        raise ValueError("the chart safety worker refused the arena or charts")
    if reply[0] != 1:
        raise RuntimeError("invalid chart safety result tag")
    result = {}
    cursor = 1
    for key, width in (("winning", 1), ("policy", 2), ("ranks", 2)):
        if cursor >= len(reply):
            raise RuntimeError("missing chart safety result field")
        start = cursor + 1
        cursor = start + width * reply[cursor]
        if cursor > len(reply):
            raise RuntimeError("truncated chart safety result")
        result[key] = (reply[start:cursor] if width == 1
                       else [reply[i:i + width] for i in range(start, cursor, width)])
    if cursor != len(reply):
        raise RuntimeError("trailing chart safety result words")
    return result


class ChartSafetyWorker(WordWorker):
    """A persistent worker can solve and check several finite games."""

    def __init__(self, executable=None):
        super().__init__("chartSafetyWorker", "CHART_SAFETY_WORKER", [31, 1], executable)

    def solve(self, states, charts):
        return _read_certificate(self.exchange(_game(1, states, charts)))

    def _check(self, opcode, states, charts, certificate):
        try:
            words = _game(opcode, states, charts)
            _write_certificate(words, certificate)
        except ValueError:
            return False
        reply = self.exchange(words)
        if reply not in ([1], [0]):
            raise RuntimeError("invalid result from the chart safety certificate checker")
        return reply == [1]

    def check(self, states, charts, certificate):
        """Audit regions, local strategies, chart coherence and decreasing loss ranks."""
        return self._check(3, states, charts, certificate)

    def verify_canonical(self, states, charts, certificate):
        """Compare against the solver's deterministic choice and least ranks."""
        return self._check(2, states, charts, certificate)


def solve_native(states, charts):
    with ChartSafetyWorker() as worker:
        return worker.solve(states, charts)


def check_native(states, charts, certificate):
    with ChartSafetyWorker() as worker:
        return worker.check(states, charts, certificate)


def verify_canonical(states, charts, certificate):
    with ChartSafetyWorker() as worker:
        return worker.verify_canonical(states, charts, certificate)
