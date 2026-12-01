"""Compile first-order named request methods into ordinary capsule instructions."""

from itertools import zip_longest

from .notation import fields, nat, sequence


def _choice(node, label):
    if not isinstance(node, dict) or len(node) != 1:
        raise ValueError(f"expected a single {label}")
    return next(iter(node.items()))


def _cases(rows, destination):
    result = {}
    for row in sequence(rows, "reply cases"):
        answer, target = sequence(row, "reply and destination", 2)
        answer = nat(answer)
        if answer in result:
            raise ValueError("duplicate reply case")
        result[answer] = destination(target)
    return result


def _destination(node, body_size):
    kind, value = _choice(node, "method destination")
    value = nat(value)
    if kind == "local":
        if value >= body_size:
            raise ValueError("local destination is outside the method body")
    elif kind != "reply":
        raise ValueError("expected local or reply method destination")
    return kind, value


def _method(body, width):
    nodes = sequence(body, "method body")
    if not 0 < len(nodes) <= width:
        raise ValueError("method needs at least one slot and must fit its declared width")

    def destination(node):
        return _destination(node, len(nodes))

    result = []
    for node in nodes:
        kind, args = _choice(node, "method instruction")
        if kind == "tail":
            result.append((nat(args), None, None))
        elif kind == "probe":
            fields(args, ["key", "cases", "default"])
            result.append((nat(args["key"]), _cases(args["cases"], destination), destination(args["default"])))
        else:
            raise ValueError("expected probe or tail method instruction")
    return result


def _layers(program):
    layers = []
    while isinstance(program, dict):
        fields(program, ["host", "width", "methods"])
        width = nat(program["width"])
        if width == 0:
            raise ValueError("method width must be positive")
        methods = {}
        for item in sequence(program["methods"], "named methods"):
            fields(item, ["name", "body"])
            name = nat(item["name"])
            if name in methods:
                raise ValueError("duplicate method name")
            methods[name] = _method(item["body"], width)
        layers.append((width, methods))
        program = program["host"]
    return sequence(program, "program"), list(reversed(layers))


def _ask(key, cases, fallback):
    return {"ask": {"key": key, "cases": [[answer, target] for answer, target in cases.items()],
                    "default": fallback}}


def _compile(host, width, methods):
    """The table at site * width + slot is om_emit(om_view(site, slot))."""
    output = []

    def host_pc(value):
        value = nat(value)
        if value >= len(host):
            raise ValueError("method host branch is outside its program")
        return value * width

    for site, instruction in enumerate(host):
        op, args = _choice(instruction, "capsule instruction")
        if op != "ask":
            # The capsule instruction encoder checks the stop/write operands.
            output.extend([instruction] * width)
            continue
        fields(args, ["key", "cases", "default"])
        name = nat(args["key"])
        host_cases = _cases(args["cases"], host_pc)
        host_default = host_pc(args["default"])
        body = methods.get(name)

        if body is None:
            output.extend([_ask(name, host_cases, host_default)] * width)
            continue

        def dispatch(target):
            kind, value = target
            if kind == "local":
                return site * width + value
            return host_cases.get(value, host_default)

        for key, choices, fallback in body:
            if choices is None:
                output.append(_ask(key, host_cases, host_default))
            else:
                targets = {answer: dispatch(target) for answer, target in choices.items()}
                output.append(_ask(key, targets, dispatch(fallback)))
        output.extend([{"return": {"bias": 0, "reply": 0, "clock": 0}}] * (width - len(body)))
    return output


def compile_family(programs):
    """Align the root and every proposed edit in a single address space."""
    tables = []
    layers = []
    for program in programs:
        table, stages = _layers(program)
        tables.append(table)
        layers.append(stages)
    stride = 1
    for stages in zip_longest(*layers, fillvalue=(1, {})):
        width = max(w for w, _ in stages)
        tables = [_compile(table, width, methods)
                  for table, (_, methods) in zip(tables, stages)]
        stride *= width
    return tables, stride


def compile_pair(original, revised):
    """The opcode-27 packet has one entry shared by its two programs."""
    if original is revised:
        (table,), stride = compile_family([original])
        return table, table, stride
    (left, right), stride = compile_family([original, revised])
    return left, right, stride
