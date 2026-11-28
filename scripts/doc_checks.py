#!/usr/bin/env python3
"""Checks on the documents.

  1. Every relative link in a tracked Markdown file points at a file that exists.
  2. OPEN.md parses: each item is "## O<n>. <title>" followed by a line
     "Status: open" or "Status: closed by <commit or file>".
  3. README.md and METATHEORY.md do not say "remains open", "remain open" or
     "still open" except on a line that links to OPEN.md. An open problem named
     in prose and absent from the ledger is how the same two items stayed open
     through six reports.

  doc_checks.py          check, exit 1 on any failure
  doc_checks.py --fix    rewrite links whose target moved (uses git renames against the given base)
"""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LINK = re.compile(r"(\]\()([^)\s]+)(\))")
OPEN_PHRASE = re.compile(r"\b(remains? open|still open)\b", re.I)


def tracked_markdown():
    out = subprocess.run(["git", "ls-files", "*.md"], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    return [ROOT / line for line in out.stdout.splitlines() if not line.startswith("attic/")]


def relative_target(target):
    if re.match(r"[a-z][a-z0-9+.-]*:", target) or target.startswith("#"):
        return None
    return target.split("#", 1)[0]


def inside(path):
    """The path exists and is in this repository."""
    resolved = Path(os.path.normpath(path))
    return resolved.exists() and (resolved == ROOT or ROOT in resolved.parents)


def broken_links(doc):
    for number, line in enumerate(doc.read_text(encoding="utf-8").splitlines(), 1):
        for _, target, _ in LINK.findall(line):
            path = relative_target(target)
            if path and not inside(doc.parent / path):
                yield number, target


def check_open():
    path = ROOT / "OPEN.md"
    if not path.exists():
        return ["OPEN.md is missing"], 0, 0
    lines = path.read_text(encoding="utf-8").splitlines()
    problems, opened, closed = [], 0, 0
    for index, line in enumerate(lines):
        if not line.startswith("## "):
            continue
        if not re.match(r"## O\d+\. \S", line):
            problems.append(f"OPEN.md:{index + 1}: heading is not '## O<n>. <title>'")
            continue
        status = next((l for l in lines[index + 1:index + 4] if l.startswith("Status:")), "")
        if status.strip() == "Status: open":
            opened += 1
        elif re.match(r"Status: closed by \S", status):
            closed += 1
        else:
            problems.append(f"OPEN.md:{index + 1}: no 'Status: open' or 'Status: closed by <where>' line")
    return problems, opened, closed


def fix(base):
    renames = {}
    out = subprocess.run(["git", "diff", "-M", "-l0", "--name-status", base, "HEAD"], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, check=True)
    for line in out.stdout.splitlines():
        fields = line.split("\t")
        if fields[0].startswith("R"):
            renames[fields[1]] = fields[2]
    old_home = {new: old for old, new in renames.items()}
    by_name = {}
    listing = subprocess.run(["git", "ls-files"], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    for tracked in listing.stdout.splitlines():
        by_name.setdefault(Path(tracked).name, []).append(tracked)
    for doc in tracked_markdown():
        now = doc.relative_to(ROOT).as_posix()
        before = Path(old_home.get(now, now)).parent

        def repair(match):
            target = match.group(2)
            path = relative_target(target)
            if not path or inside(doc.parent / path):
                return match.group(0)
            anchor = target[len(path):]
            old = os.path.normpath((before / path).as_posix())
            new = renames.get(old, old)
            if old.startswith("..") or not (ROOT / new).exists():
                # Moved more than once: find the file by name if the name is unique.
                found = by_name.get(Path(path).name, [])
                if len(found) != 1:
                    return match.group(0)
                new = found[0]
            return match.group(1) + os.path.relpath(ROOT / new, doc.parent) + anchor + match.group(3)

        text = doc.read_text(encoding="utf-8")
        fixed = LINK.sub(repair, text)
        if fixed != text:
            doc.write_text(fixed, encoding="utf-8")


def main(argv):
    if argv[:1] == ["--fix"]:
        fix(argv[1] if len(argv) > 1 else "main")
        return 0
    status = 0
    for doc in tracked_markdown():
        for number, target in broken_links(doc):
            print(f"{doc.relative_to(ROOT)}:{number}: broken link {target}")
            status = 1
    problems, opened, closed = check_open()
    for problem in problems:
        print(problem)
        status = 1
    print(f"OPEN.md: {opened} open, {closed} closed")
    for name in ("README.md", "METATHEORY.md"):
        for number, line in enumerate((ROOT / name).read_text(encoding="utf-8").splitlines(), 1):
            if OPEN_PHRASE.search(line) and "OPEN.md" not in line:
                print(f"{name}:{number}: says something is open without linking its OPEN.md item")
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
