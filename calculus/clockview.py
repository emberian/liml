"""Read a capsule's archived questions through a chain of finite observation charts."""
from .notation import fields, nat, sequence


def _mark(value):
    value = nat(value)
    if value > 1:
        raise ValueError("clock mark must be 0 or 1")
    return value


def _unique(rows, key, label):
    rows.sort(key=key)
    if any(key(left) == key(right) for left, right in zip(rows, rows[1:])):
        raise ValueError(f"duplicate {label}")
    return rows


def validate_charts(charts):
    """Return canonical charts in program order, with sorted finite tables."""
    out = []
    for chart in sequence(charts, "charts"):
        fields(chart, [], ["names", "read"])
        names = []
        for row in sequence(chart.get("names", []), "names"):
            q, k = sequence(row, "name row", 2)
            names.append([nat(q), nat(k)])
        fibers = []
        for row in sequence(chart.get("read", []), "read"):
            q, table = sequence(row, "reply fiber", 2)
            entries = []
            for entry in sequence(table, "reply table"):
                a, b, v, m = sequence(entry, "reply row", 4)
                entries.append([nat(a), _mark(b), nat(v), _mark(m)])
            fibers.append([nat(q), _unique(entries, lambda x: x[:2], "raw answer and mark")])
        out.append({"names": _unique(names, lambda x: x[0], "source name"),
                    "read": _unique(fibers, lambda x: x[0], "reply fiber")})
    return out


def _indices(charts):
    return [(dict(c["names"]), {q: {(a, b): (v, m) for a, b, v, m in table}
                                for q, table in c["read"]})
            for c in validate_charts(charts)]


def _path(indices, key):
    """Retain the original key at each chart for contravariant reply decoding."""
    tables = []
    for names, fibers in indices:
        tables.append(fibers.get(key))
        key = names.get(key, key)
    return key, tables


def _decode(tables, answer):
    for table in reversed(tables):
        if table is not None:
            answer = table.get(answer)
            if answer is None:
                return None
    return answer


def physical_key(charts, logical_key):
    return _path(_indices(charts), nat(logical_key))[0]


def project(charts, logical_key, raw_value, raw_mark):
    _, tables = _path(_indices(charts), nat(logical_key))
    return _decode(tables, (nat(raw_value), _mark(raw_mark)))


def _evidence(doc):
    raw = {}
    for row in sequence(doc.get("facts", []), "facts"):
        q, a, b = sequence(row, "physical observation", 3)
        q = nat(q)
        if q in raw:
            raise ValueError("duplicate physical fact key")
        raw[q] = nat(a), _mark(b)
    return _indices(doc["charts"]), raw


def materialize(doc):
    """Emit the finite fact packet used by oc_image_run, with HOL's last-occurrence nub."""
    indices, raw = _evidence(doc)
    keys = [nat(sequence(row, "archived observation", 3)[0])
            for row in sequence(doc.get("prefix", []), "prefix")]
    for instruction in sequence(doc.get("revised", doc["program"]), "revised program"):
        if isinstance(instruction, dict) and "ask" in instruction:
            keys.append(nat(instruction["ask"]["key"]))
    visible = []
    for q in reversed(dict.fromkeys(reversed(keys))):
        k, tables = _path(indices, q)
        if k in raw:
            answer = _decode(tables, raw[k])
            if answer is not None:
                visible.append([q, *answer])
    return visible


def raw_prefix(doc, prefix):
    """Recover the exact physical observations for the prefix retained by the native worker."""
    indices, raw = _evidence(doc)
    origins = []
    for row in prefix:
        q, a, b = sequence(row, "retained observation", 3)
        k, tables = _path(indices, nat(q))
        if k not in raw or _decode(tables, raw[k]) != (nat(a), _mark(b)):
            raise ValueError("retained observation has no matching physical fact at this cut")
        origins.append([k, *raw[k]])
    return origins
