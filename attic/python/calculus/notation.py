"""Primitive shapes shared by the JSON notations for resident judgments."""


def fields(value, required, optional=()):
    if not isinstance(value, dict) or not set(required) <= value.keys() <= set(required) | set(optional):
        raise ValueError(f"expected fields {', '.join(required)} with optional fields {', '.join(optional) or 'none'}")
    return value


def sequence(value, label, length=None):
    if not isinstance(value, list) or length is not None and len(value) != length:
        size = "" if length is None else f" of length {length}"
        raise ValueError(f"{label} requires a list{size}")
    return value


def nat(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a natural number")
    return value
