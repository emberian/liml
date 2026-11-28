#!/usr/bin/env python3
"""Import-graph reachability for the Agda and HOL trees.

Agda: the live tree is cubical/*.agda. Every module there must be imported,
directly or transitively, by cubical/Resident.agda.

HOL: the live tree is hol/*Script.sml and cake/*Script.sml. Every theory there
must be an ancestor of, or equal to, a root named in ROOTS (one theory per
line, '#' comments). The roots are the theories whose code is shipped in a
worker, the theories that state a fact about a shipped worker, and the
theories loaded at run time.

Anything else belongs under attic/, which this script does not gate.

  reachability.py            report and exit 1 if a live module is unreachable
  reachability.py --list     print "agda|hol|cake <name> live|dead" for all
  reachability.py --json     the graphs and closures as JSON
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AGDA_ROOT = "Resident"
AGDA_IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([A-Za-z0-9_.']+)", re.M)


def strip_agda_comments(text):
    text = re.sub(r"\{-(?!#).*?-\}", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def agda_graph(directory):
    graph = {}
    for path in sorted(directory.glob("*.agda")):
        imports = set(AGDA_IMPORT.findall(strip_agda_comments(path.read_text(encoding="utf-8"))))
        graph[path.stem] = imports
    local = set(graph)
    return {name: sorted(deps & local) for name, deps in graph.items()}


def strip_sml_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth:
            depth -= 1
            i += 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def hol_theory_deps(path):
    text = strip_sml_comments(path.read_text(encoding="utf-8", errors="replace"))
    deps = set()
    block = re.search(r"^Ancestors\b(.*?)(?=^(?:Libs\b|\S))", text, flags=re.S | re.M)
    if block:
        deps |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", block.group(1)))
    for clause in re.findall(r"\bopen\b([^;]*)", text):
        deps |= {name[:-6] for name in re.findall(r"\b(\w+)Theory\b", clause)}
    deps |= set(re.findall(r"\b(\w+)Theory\.", text))
    deps |= {name[:-6] for name in re.findall(r"\bload\s*\"(\w+Theory)\"", text)}
    return deps


def hol_graph(directories):
    """Theories by name; ML libraries (fooLib.sml) are nodes named fooLib."""
    graph, where, texts = {}, {}, {}
    for directory in directories:
        for path in sorted(directory.glob("*Script.sml")):
            name = path.name[: -len("Script.sml")]
            graph[name] = hol_theory_deps(path)
            where[name] = directory.name
            texts[name] = path
        for path in sorted(directory.glob("*Lib.sml")):
            graph[path.stem] = hol_theory_deps(path)
            where[path.stem] = directory.name
            texts[path.stem] = path
    libraries = [name for name in graph if name.endswith("Lib")]
    for name, path in texts.items():
        text = strip_sml_comments(path.read_text(encoding="utf-8", errors="replace"))
        graph[name] |= {lib for lib in libraries if lib != name and re.search(r"\b%s\b" % lib, text)}
    local = set(graph)
    return {name: sorted(deps & local) for name, deps in graph.items()}, where


def hol_file(where, name):
    return f"{where[name]}/{name}.sml" if name.endswith("Lib") else f"{where[name]}/{name}Script.sml"


def closure(graph, roots):
    seen, stack = set(), list(roots)
    while stack:
        node = stack.pop()
        if node in seen or node not in graph:
            continue
        seen.add(node)
        stack.extend(graph[node])
    return seen


def read_roots(path):
    roots = []
    for line in path.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            roots.append(line)
    return roots


def main(argv):
    agda = agda_graph(ROOT / "cubical")
    agda_live = closure(agda, [AGDA_ROOT])
    hol, where = hol_graph([ROOT / "hol", ROOT / "cake"])
    roots = read_roots(ROOT / "ROOTS") if (ROOT / "ROOTS").exists() else []
    missing_roots = [name for name in roots if name not in hol]
    hol_live = closure(hol, roots)
    agda_dead = sorted(set(agda) - agda_live)
    hol_dead = sorted(set(hol) - hol_live)

    if "--json" in argv:
        json.dump({"agda": agda, "agda_live": sorted(agda_live), "hol": hol, "where": where,
                   "hol_roots": roots, "hol_live": sorted(hol_live)}, sys.stdout)
        return 0
    if "--list" in argv:
        for name in sorted(agda):
            print("agda", name, "live" if name in agda_live else "dead")
        for name in sorted(hol):
            print(where[name], name, "live" if name in hol_live else "dead")
        return 0

    print(f"Agda: {len(agda_live)} of {len(agda)} modules in cubical/ are reachable from {AGDA_ROOT}.agda")
    print(f"HOL:  {len(hol_live)} of {len(hol)} theories and libraries in hol/ and cake/ are reachable "
          f"from {len(roots)} roots in ROOTS")
    status = 0
    for name in missing_roots:
        print(f"ROOTS names a theory that is not in hol/ or cake/: {name}")
        status = 1
    for name in agda_dead:
        print(f"unreachable: cubical/{name}.agda")
        status = 1
    for name in hol_dead:
        print(f"unreachable: {hol_file(where, name)}")
        status = 1
    if status:
        print("Import it from a root that uses it, or git mv it to attic/.")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
