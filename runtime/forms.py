"""Quote editable resident source for fresh execution in another world.

An edit names one expression occurrence in the authored program. Child indices
traverse the operands of add, eq, or if. A field reference is a leaf. Reusing
one fresh name in several edits deliberately binds those occurrences together.
For emit, the operand names select outer binding expressions. Its nested
program is a separate parameter scope.
"""
if __package__:
    from .language import OPERATORS, expression_fields, instantiate, validate_form_membrane
else:
    from language import OPERATORS, expression_fields, instantiate, validate_form_membrane


def _parameters(expr):
    if isinstance(expr, dict):
        op, value = next(iter(expr.items()))
        if op == "param":
            yield value
        elif op in OPERATORS:
            for child in value:
                yield from _parameters(child)


def quote_form(program, edits):
    """Copy source, replacing named expression occurrences by fresh parameters."""
    source = instantiate(program, {})
    if not isinstance(edits, list):
        raise ValueError("edits must be a list")
    existing = set()
    for step in source:
        kind, args = next(iter(step.items()))
        fields, names = expression_fields(kind, args)
        for name in names:
            existing.update(_parameters(fields[name]))
        if kind == "emit":
            for pin in args.get("membrane", []):
                for expr in pin.get("live", {}).values():
                    existing.update(_parameters(expr))

    selected = {}
    for edit in edits:
        if not isinstance(edit, dict) or edit.keys() != {"pc", "operand", "path", "name"}:
            raise ValueError("an edit needs pc, operand, path and name")
        pc, operand = edit["pc"], edit["operand"]
        path, name = edit["path"], edit["name"]
        if type(pc) is not int or not 0 <= pc < len(source):
            raise ValueError("edited instruction out of range")
        kind, args = next(iter(source[pc].items()))
        fields, names = expression_fields(kind, args)
        if not isinstance(operand, str) or operand not in names:
            raise ValueError("edit must select an expression operand")
        if not isinstance(path, list) or any(type(i) is not int or i < 0 for i in path):
            raise ValueError("path must contain nonnegative child indices")
        if not isinstance(name, str) or not name.strip() or name in existing:
            raise ValueError("edited occurrence requires a fresh parameter name")

        path = tuple(path)
        paths = selected.setdefault((pc, operand), [])
        if any(old[:len(path)] == path or path[:len(old)] == old for old in paths):
            raise ValueError("selected occurrences overlap")
        paths.append(path)
        parent, key = fields, operand
        for index in path:
            node = parent[key]
            if not isinstance(node, dict):
                raise ValueError("path traverses a leaf")
            operator, children = next(iter(node.items()))
            if operator not in OPERATORS or index >= len(children):
                raise ValueError("missing expression child")
            parent, key = children, index
        parent[key] = {"param": name}
    return {"version": 1, "program": source}


def read_form(form):
    """Ordinary planting starts a fresh journal. Only the publisher resolves frozen pins."""
    if (not isinstance(form, dict) or not {"version", "program"} <= form.keys() <=
            {"version", "program", "membrane"}
            or type(form["version"]) is not int or form["version"] != 1):
        raise ValueError("invalid resident source form")
    source = instantiate(form["program"], {})
    if "membrane" in form:
        validate_form_membrane(form["membrane"], source)
    return source
