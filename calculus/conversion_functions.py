"""Form, carry and apply typed conversion functions. Run the resulting scripts on opcode 33."""
import argparse
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculus.check import load
from calculus.function_codec import package_words, read_package
from calculus.function_link import decode_ref, join_tree, link_tree, rebase_value
from calculus.notation import fields, nat, sequence
from calculus.script import _action, _constructor, execute, phase_word
from runtime import json_words


def _type(value):
    if value in ("Script", "Addr"):
        return value
    domain, result = sequence(fields(value, ["arrow"])["arrow"], "arrow", 2)
    return {"arrow": [_type(domain), _type(result)]}


def _reference(name):
    if isinstance(name, dict) and "cap" in name:
        return [1, nat(fields(name, ["cap"])["cap"])]
    return [0, phase_word(name)]


def _reference_name(ref):
    kind, depth = ref
    if kind == 1:
        return {"cap": depth}
    return "now" if depth == 0 else {"past": depth - 1}


def _literal(source, tail):
    if source == "id":
        return tail
    tag, args = _constructor(source, "literal script")
    if tag == "do":
        address, action = sequence(args, tag, 2)
        return [1, _reference(address), _action(action, "exact"), tail]
    if tag == "seq":
        for child in reversed(sequence(args, tag)):
            tail = _literal(child, tail)
        return tail
    if tag == "if":
        address, ix, value, yes, no = sequence(args, tag, 5)
        return [2, _reference(address), nat(ix), nat(value), _literal(yes, tail), _literal(no, tail)]
    raise ValueError(f"unknown literal script constructor {tag!r}")


def elaborate(source):
    tag, args = _constructor(source, "conversion function term")
    if tag == "var":
        return [0, nat(args)]
    if tag == "lam":
        domain, body = sequence(args, tag, 2)
        return [1, _type(domain), elaborate(body)]
    if tag == "app":
        fn, arg = sequence(args, tag, 2)
        return [2, elaborate(fn), elaborate(arg)]
    if tag == "script":
        return [3, _literal(args, [0])]
    if tag == "addr":
        return [4, _reference(args)]
    if tag == "do":
        address, action = sequence(args, tag, 2)
        return [5, elaborate(address), _action(action, "exact")]
    if tag == "seq":
        first, second = sequence(args, tag, 2)
        return [6, elaborate(first), elaborate(second)]
    if tag == "if":
        address, ix, value, yes, no = sequence(args, tag, 5)
        return [7, elaborate(address), nat(ix), nat(value), elaborate(yes), elaborate(no)]
    raise ValueError(f"unknown conversion function term {tag!r}")


def _check_ref(ref, size):
    if ref[0] == 1 and ref[1] >= size:
        raise ValueError("capture index outside the package's pool")


def _check_tree(tree, size):
    pending = [tree]
    while pending:
        node = pending.pop()
        if node[0] != 0:
            _check_ref(node[1], size)
        if node[0] == 1:
            pending.append(node[3])
        elif node[0] == 2:
            pending.extend(node[4:])


def _expect_type(actual, expected):
    if actual != expected:
        raise ValueError(f"expected type {expected!r}, received {actual!r}")


def _infer(term, context, size):
    tag = term[0]
    if tag == 0:
        if term[1] >= len(context):
            raise ValueError("unbound variable in conversion function")
        return context[term[1]]
    if tag == 1:
        return {"arrow": [term[1], _infer(term[2], [term[1], *context], size)]}
    if tag == 2:
        fn = _infer(term[1], context, size)
        if not isinstance(fn, dict):
            raise ValueError("application requires a function")
        domain, result = fn["arrow"]
        _expect_type(_infer(term[2], context, size), domain)
        return result
    if tag == 3:
        _check_tree(term[1], size)
        return "Script"
    if tag == 4:
        _check_ref(term[1], size)
        return "Addr"
    if tag == 5:
        _expect_type(_infer(term[1], context, size), "Addr")
    elif tag == 6:
        for child in term[1:]:
            _expect_type(_infer(child, context, size), "Script")
    elif tag == 7:
        _expect_type(_infer(term[1], context, size), "Addr")
        for child in term[4:]:
            _expect_type(_infer(child, context, size), "Script")
    return "Script"


def _value_type(value, size):
    tag = value[0]
    if tag == 0:
        _check_tree(value[1], size)
        return "Script"
    if tag == 1:
        _check_ref(value[1], size)
        return "Addr"
    domain, body, env = value[1:]
    context = [domain, *(_value_type(item, size) for item in env)]
    return {"arrow": [domain, _infer(body, context, size)]}


def _eval(term, env, fuel):
    if fuel == 0:
        raise ValueError("conversion function evaluation exhausted its depth budget")
    child_fuel = None if fuel is None else fuel - 1
    tag = term[0]
    if tag == 0:
        return env[term[1]]
    if tag == 1:
        return [2, term[1], term[2], env]
    if tag == 2:
        fn = _eval(term[1], env, child_fuel)
        arg = _eval(term[2], env, child_fuel)
        return _eval(fn[2], [arg, *fn[3]], child_fuel)
    if tag == 3:
        return [0, term[1]]
    if tag == 4:
        return [1, term[1]]
    first = _eval(term[1], env, child_fuel)[1]
    if tag == 5:
        return [0, [1, first, term[2], [0]]]
    if tag == 6:
        second = _eval(term[2], env, child_fuel)[1]
        return [0, join_tree(first, second)]
    yes = _eval(term[4], env, child_fuel)[1]
    no = _eval(term[5], env, child_fuel)[1]
    return [0, [2, first, term[2], term[3], yes, no]]


def package_type(package):
    # Assert the complete constructor grammar before traversing an imported
    # body; latent bodies and every captured environment entry are checked.
    package_words(package)
    return _value_type(package["value"], len(package["pool"]))


def form_package(expression, frames, fuel=None):
    pool = [[nat(word) for word in sequence(frame, "captured frame")] for frame in sequence(frames, "frame pool")]
    term = elaborate(expression)
    _infer(term, [], len(pool))
    return {"pool": pool, "value": _eval(term, [], None if fuel is None else nat(fuel))}


def apply_package(function, argument, fuel=None):
    fn_type = package_type(function)
    if not isinstance(fn_type, dict):
        raise ValueError("application requires a function-valued package")
    _expect_type(package_type(argument), fn_type["arrow"][0])
    fn_pool = function["pool"]
    arg = rebase_value(argument["value"], len(fn_pool))
    # The received function and argument occupy the two slots of the HOL
    # application frame. The call itself contributes one formation level.
    application = [2, [0, 0], [0, 1]]
    value = _eval(application, [function["value"], arg], None if fuel is None else nat(fuel))
    return {"pool": [*fn_pool, *argument["pool"]], "value": value}


def link_checkpoint(package, live_history):
    _expect_type(package_type(package), "Script")
    history = sequence(live_history, "caller history")
    if not history:
        raise ValueError("a conversion invocation needs a current caller frame")
    pool = package["pool"]
    code = link_tree(package["value"][1], len(history), len(pool))
    return {"code": code, "pc": 0, "history": [*history, *pool], "path": []}


def mark_trace(result, initial_live_length, pool_length):
    live = nat(initial_live_length)
    size = nat(pool_length)
    trace = []
    for event in result["trace"]:
        ref = decode_ref(phase_word(event["phase"]), live, size)
        trace.append(dict(event, source_phase=_reference_name(ref)))
        live += 1
    marked = dict(result, trace=trace, live_frames=live)
    if result["status"] != "done":
        checkpoint = result["checkpoint"]
        row = checkpoint["code"][checkpoint["pc"]]
        marked["blocked_source_phase"] = _reference_name(decode_ref(row[1], live, size))
    return marked


def _load_value(path):
    published = fields(load(path), ["words", "type"])
    package = read_package(published["words"])
    _expect_type(package_type(package), _type(published["type"]))
    return package


def _history(path):
    saved = load(path)
    image = saved.get("checkpoint", saved)
    history = sequence(fields(image, ["code", "history", "path", "pc"])["history"], "caller history")
    if "live_frames" in saved:
        live = nat(saved["live_frames"])
        if not len(image["path"]) < live <= len(history):
            raise ValueError("invalid live frame count in portable invocation")
        return history[:live]
    return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    form = sub.add_parser("form", help="elaborate a closed expression and write its portable value")
    form.add_argument("expression", type=Path)
    form.add_argument("--capture", nargs=2, action="append", default=[], metavar=("CHECKPOINT", "DEPTH"),
                      help="capture frame DEPTH from a checkpoint, newest first")
    form.add_argument("--fuel", type=int, help="bound the depth of pure evaluation")
    apply = sub.add_parser("apply", help="apply a portable function to a portable value")
    apply.add_argument("function", type=Path)
    apply.add_argument("argument", type=Path)
    apply.add_argument("--fuel", type=int, help="bound the depth of the function body evaluation")
    inspect = sub.add_parser("inspect", help="decode the stored closure, body and lexical environment")
    inspect.add_argument("package", type=Path)
    run = sub.add_parser("run", help="link a script value to a caller history and execute opcode 33")
    run.add_argument("package", type=Path)
    run.add_argument("--live", required=True, type=Path, help="native script checkpoint supplying the caller history")
    run.add_argument("--facts", type=Path, help="current fact triples")
    run.add_argument("--budget", type=int, help="number of primitive attempts (default: row count)")
    run.add_argument("--checkpoint", type=Path, help="resume a previous invocation's checkpoint")
    args = parser.parse_args()
    try:
        if args.command == "form":
            frames = []
            for filename, depth in args.capture:
                history = _history(Path(filename))
                index = nat(int(depth))
                if index >= len(history):
                    raise ValueError("captured frame is absent")
                frames.append(history[index])
            package = form_package(load(args.expression), frames, args.fuel)
        elif args.command == "apply":
            package = apply_package(_load_value(args.function), _load_value(args.argument), args.fuel)
        else:
            package = _load_value(args.package)
        if args.command == "inspect":
            result = {"type": package_type(package), **package}
        elif args.command == "run":
            history = _history(args.live)
            initial = link_checkpoint(package, history)
            image = initial
            if args.checkpoint:
                saved = load(args.checkpoint)
                image = fields(saved.get("checkpoint", saved), ["code", "pc", "history", "path"])
                if image["code"] != initial["code"] or image["history"][len(image["path"]):] != initial["history"]:
                    raise ValueError("checkpoint belongs to another conversion invocation")
            budget = len(image["code"]) if args.budget is None else nat(args.budget)
            result = mark_trace(execute(image, load(args.facts) if args.facts else [], budget),
                                len(history), len(package["pool"]))
        else:
            result = {"words": package_words(package), "type": package_type(package)}
    except (AttributeError, IndexError, KeyError, TypeError, ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot process conversion function: {exc}\n")
    print(json_words.dumps(result, indent=2))
    return 1 if result.get("status") in ("missing-cut", "refused") else 0


if __name__ == "__main__":
    raise SystemExit(main())
