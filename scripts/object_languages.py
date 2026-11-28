#!/usr/bin/env python3
"""Alarm when the live tree holds more than one object language.

An object language here is a datatype of terms, expressions, programs or
instructions: in Agda a `data` named Tm, Term, Expr, Exp, Body or Raw; in HOL
a Datatype whose name ends in term, tm, expr, expression, prog, program,
instr or _ins. Each one found in cubical/, hol/ or cake/ must have a line in LANGUAGES
("file<TAB>type<TAB>what it is"). A datatype that is not listed fails the
check: extend an existing language instead of starting another, or add the
line and say in OPEN.md why a new one was needed.

The count is printed on every run. The target is one.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AGDA = re.compile(r"^\s*data\s+(Tm|Term|Expr|Exp|Body|Raw)\b", re.M)
HOL_BLOCK = re.compile(r"^Datatype:(.*?)^End", re.S | re.M)
HOL_NAME = re.compile(r"(?:^|;)\s*(?:\([^)]*\)\s*|'\w+\s+)?(\w*(?:term|tm|expr|expression|prog|program|instr|_ins))\s*=", re.M)


def found():
    out = set()
    for path in sorted((ROOT / "cubical").glob("*.agda")):
        text = re.sub(r"--.*", "", path.read_text(encoding="utf-8"))
        for name in set(AGDA.findall(text)):
            out.add((f"cubical/{path.name}", name))
    for directory in ("hol", "cake"):
        for path in sorted((ROOT / directory).glob("*Script.sml")):
            text = path.read_text(encoding="utf-8", errors="replace")
            for block in HOL_BLOCK.findall(text):
                for name in HOL_NAME.findall(block):
                    out.add((f"{directory}/{path.name}", name))
    return out


def main(argv):
    languages = found()
    if "--list" in argv:
        for path, name in sorted(languages):
            print(f"{path}\t{name}")
        return 0
    listed = set()
    ledger = ROOT / "LANGUAGES"
    if ledger.exists():
        for line in ledger.read_text().splitlines():
            if line and not line.startswith("#"):
                fields = line.split("\t")
                listed.add((fields[0], fields[1]))
    print(f"object languages in the live tree: {len(languages)} (target: 1)")
    status = 0
    for path, name in sorted(languages - listed):
        print(f"NEW OBJECT LANGUAGE: {name} in {path} is not in LANGUAGES")
        status = 1
    for path, name in sorted(listed - languages):
        print(f"LANGUAGES lists {name} in {path}, which no longer exists; delete the line")
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
