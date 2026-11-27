"""Evaluate an authored resident effect program in the finite dock vat using HOL4."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from calculus.check import load, nat, sequence


def constructor(node):
    if not isinstance(node, dict) or len(node) != 1:
        raise ValueError("expected a single resident constructor")
    return next(iter(node.items()))


def expression(node):
    name, index = constructor(node)
    if name not in ("lit", "var"):
        raise ValueError(f"unknown expression {name!r}")
    return f"({'DLit' if name == 'lit' else 'DVar'} {nat(index)})"


def program(node):
    name, args = constructor(node)
    commands = {"ask": "DAsk", "await": "DAwait", "reclock": "DReclock", "regraft": "DRegraft"}
    if name in commands:
        return f"(DCall {commands[name]} {expression(args)})"
    if name == "return":
        return f"(DReturn {expression(args)})"
    if name in ("test", "alt", "bind"):
        left, right = sequence(args, name, 2)
        render = expression if name == "test" else program
        return f"(D{name.capitalize()} {render(left)} {render(right)})"
    raise ValueError(f"unknown resident effect {name!r}")


def run(node, *, registry="offline", start="fresh", carry=None, carry_registry="online"):
    if registry not in ("online", "offline") or start not in ("fresh", "direct", "visited"):
        raise ValueError("unknown registry or starting history")
    if carry_registry not in ("online", "offline"):
        raise ValueError("unknown historical registry")
    request = f"{registry}\n{start}\n{program(node)}\n"
    if carry is None:
        request += "none\n"
    else:
        request += f"{carry_registry}\n{program(carry)}\n"
    default = str(Path(os.environ["HOLDIR"]) / "bin/hol") if "HOLDIR" in os.environ else "hol"
    completed = subprocess.run(
        [os.environ.get("HOL", default), "run", "-q", "calculus/run.sml"],
        cwd=ROOT, input=request, capture_output=True, text=True,
    )
    prefix = "RESIDENT_RUN "
    lines = [line[len(prefix):] for line in completed.stdout.splitlines() if line.startswith(prefix)]
    if completed.returncode or len(lines) != 1:
        detail = (completed.stdout + completed.stderr).strip()[-2000:]
        raise RuntimeError(detail or "HOL produced no judgment; set HOLDIR to the HOL4 tree used by make proof")
    result = {"registry": registry, "start": start, **json.loads(lines[0])}
    if carry is not None:
        result["carry_registry"] = carry_registry
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("--registry", choices=("online", "offline"), default="offline")
    parser.add_argument("--start", choices=("fresh", "direct", "visited"), default="fresh")
    parser.add_argument("--carry", type=Path, help="run this prefix and resume the continuation at each success")
    parser.add_argument("--carry-registry", choices=("online", "offline"), default="online",
                        help="registry for the carrying prefix (default online)")
    args = parser.parse_args()
    try:
        carry = load(args.carry) if args.carry is not None else None
        result = run(load(args.program), registry=args.registry, start=args.start,
                     carry=carry, carry_registry=args.carry_registry)
    except (ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.exit(2, f"Cannot evaluate resident program: {exc}\n")
    print(json.dumps(result, indent=2))
    return 0 if result["scoped"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
