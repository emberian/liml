"""JSON for resident tapes, receipts and journals with unbounded integer tokens."""
import json

from .language import decimal_integer, decimal_text


def loads(text, **options):
    return json.loads(text, parse_int=decimal_integer, **options)


def dumps(value, *, sort_keys=False, indent=None):
    """Use compact wire notation by default. Indentation is measured in spaces."""
    def encode(node, level):
        if type(node) is int:
            return decimal_text(node)
        if isinstance(node, dict):
            keys = sorted(node) if sort_keys else node
            colon = ":" if indent is None else ": "
            entries = []
            for key in keys:
                if isinstance(key, str):
                    name = key
                elif key is None or isinstance(key, (bool, int, float)):
                    name = encode(key, 0)
                else:
                    raise TypeError("unsupported JSON object key")
                entries.append(json.dumps(name) + colon + encode(node[key], level + 1))
            left, right = "{", "}"
        elif isinstance(node, (list, tuple)):
            entries = [encode(child, level + 1) for child in node]
            left, right = "[", "]"
        else:
            return json.dumps(node, allow_nan=False)
        if indent is None or not entries:
            return left + ",".join(entries) + right
        inner = "\n" + " " * (indent * (level + 1))
        outer = "\n" + " " * (indent * level)
        return left + inner + ("," + inner).join(entries) + outer + right

    return encode(value, 0)
