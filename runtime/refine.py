"""Compose a published resident read with a recipient's finite read protocol.

The fragment shares the prefix's row bindings and names for open parameters.
Each ask extends its scope by one statement. The fragment's *last* statement
binds the original read's variable in the suffix, including metadata such as
issuer and slot. Planting the returned form issues fresh questions.
"""

if __package__:
    from .forms import quote_form, read_form
    from .language import OPERATORS, expression_fields
else:
    from forms import quote_form, read_form
    from language import OPERATORS, expression_fields


def _rename(expr, index):
    if isinstance(expr, dict):
        op, value = next(iter(expr.items()))
        if op == "field":
            row, field = value
            return {op: [index(row), field]}
        if op in OPERATORS:
            return {op: [_rename(child, index) for child in value]}
    return expr


def refine_read(form, pc, fragment):
    """Replace an ask occurrence and reindex every later use of its reply."""
    if isinstance(form, dict) and "membrane" in form:
        raise ValueError("refine the emitter before it publishes the membrane")
    program = read_form(form)
    if type(pc) is not int or not 0 <= pc < len(program) or "ask" not in program[pc]:
        raise ValueError("refinement must select an ask instruction")
    if not isinstance(fragment, list) or not fragment:
        raise ValueError("a read protocol needs at least one ask")
    if any(not isinstance(step, dict) or step.keys() != {"ask"} for step in fragment):
        raise ValueError("a read protocol can contain only asks")

    replaced = sum("ask" in step for step in program[:pc])
    added = len(fragment) - 1

    def index(row):
        return row if row < replaced else row + added

    result = program[:pc] + fragment
    for step in program[pc + 1:]:
        kind, args = next(iter(step.items()))
        expressions, names = expression_fields(kind, args)
        renamed = args.copy()
        new_exprs = {name: _rename(expressions[name], index) for name in names}
        if kind == "emit":
            # A nested template creates its own chronological row scope.
            renamed["bind"] = new_exprs
            if "membrane" in args:
                # Pins are ordered by the inner asks but read the emitter's rows.
                policy = []
                for port in args["membrane"]:
                    if "freeze" in port:
                        policy.append({"freeze": index(port["freeze"])})
                    elif "live" in port:
                        policy.append({"live": {
                            key: _rename(expr, index) for key, expr in port["live"].items()
                        }})
                    else:
                        policy.append(port)
                renamed["membrane"] = policy
        else:
            renamed.update(new_exprs)
        if "cite" in args:
            renamed["cite"] = [index(row) for row in args["cite"]]
        result.append({kind: renamed})
    # Validate fragment scope in its actual prefix and clone all inserted code.
    return quote_form(result, [])
