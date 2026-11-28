"""Read a finite partial predicate from a receiver-selected immutable table."""
from bisect import bisect_left

from calculus.notation import fields, nat
from .capsule_store import digest
from .environment_queries import LeafAnswer
from .language import decimal_text
from .operation_program import decode_value, encode_value
from .vat import Refused


PARTIAL_BOOL = ('Pair', 'Bool', 'Bool')
PROFILE = int.from_bytes(b'liml/peek/1', 'big')


def bind(store, graph, row):
    """Grant the whole selected method. A missing argument is a closed, root-relative answer."""
    fields(row, ('query', 'knowledge'))
    spec = fields(row['knowledge'], ('root', 'method'))
    root, method = nat(spec['root']), nat(spec['method'])
    name = row['query']
    if not isinstance(name, str) or name not in graph.leaves or graph.signatures[name][1] != PARTIAL_BOOL:
        raise Refused('a knowledge method must be a typed predicate returning Pair Bool Bool')
    subject = graph.signatures[name][0]
    source_type = int(digest(subject), 16)
    cells = None

    def peek(argument):
        nonlocal cells
        if cells is None:
            table = store.one('SELECT content FROM roots WHERE id=?', decimal_text(root))
            if not isinstance(table, dict) or table.get('kind') != 'table':
                raise Refused('knowledge requires an existing immutable table')
            keys, truths = [], []
            # Store.publish sorts all (method,key) cells and rejects duplicate
            # addresses. Check the whole interpreted method before citing a gap.
            for tag, key, bit in table['entries']:
                if tag == method:
                    decode_value(subject, key)
                    if keys and key <= keys[-1]:
                        raise Refused('knowledge method must have distinct keys in ascending order')
                    truths.append(decode_value('Bool', bit))
                    keys.append(key)
            cells = keys, truths, int(digest(table), 16)
        keys, truths, table_id = cells
        key = encode_value(subject, argument)
        i = bisect_left(keys, key)
        known = i < len(keys) and keys[i] == key
        value = truths[i] if known else False
        # The index is within this method, at the attested row or its insertion
        # point. Outcomes 0/1/2 denote unknown/known-false/known-true.
        origin = (PROFILE, store.world, root, method, source_type, table_id, key, i,
                  (1 + int(value)) if known else 0)
        return LeafAnswer((known, value), origin)

    return name, peek
