#!/usr/bin/env python3
"""Does any example's output depend on a proved check saying no?

For every examples/*.py this runs the example three ways through
scripts/worker_shim.py:

  1. twice unchanged, recording each native call and whether it was refused;
  2. once for every check that refused something, with that check's refusals
     replaced by acceptance;
  3. once with every refusal of every check replaced.

An example is SENSITIVE when some replacement changes its exit code or its
output. It is INSENSITIVE when native checks refuse something and no
replacement changes anything, and it has NO REFUSAL when no native check
refuses anything, so a worker that accepted everything would give the same
run. NO NATIVE CALL means the example never reaches a worker.

Exit status 1 if an example that is not listed in scripts/mutation-known.txt
is INSENSITIVE, has NO REFUSAL or makes NO NATIVE CALL, or if a listed example
has become SENSITIVE (delete its line). The list is the debt.

  accept_mutation.py [-j N] [--timeout S] [--write-known] [example.py ...]
"""
import argparse
import collections
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KNOWN = ROOT / "scripts" / "mutation-known.txt"
# These need a browser, a Candle binary, or a terminal.
SKIP = {"spatial_live.py"}


def normalize(text):
    text = re.sub(r"/[^\s'\"]*/(tmp|T|var)[^\s'\"]*", "<path>", text)
    text = re.sub(r"\b\d+\.\d+ ?(s|ms|seconds)\b", "<time>", text)
    text = re.sub(r"\b(127\.0\.0\.1|localhost):\d+", "<address>", text)
    return re.sub(r"\b[0-9a-f]{32}\b", "<id>", text)


def run(example, accept, timeout, log=None):
    env = dict(os.environ, LIML_WORKER_SHIM="1", PYTHONDONTWRITEBYTECODE="1",
               PYTHONPATH=str(ROOT), PYTHONHASHSEED="0")
    env.pop("LIML_SHIM_ACCEPT", None)
    env.pop("LIML_SHIM_LOG", None)
    if accept:
        env["LIML_SHIM_ACCEPT"] = accept
    if log:
        env["LIML_SHIM_LOG"] = log
    with tempfile.TemporaryDirectory() as scratch:
        env["TMPDIR"] = scratch
        try:
            done = subprocess.run([sys.executable, "-B", str(example)], cwd=ROOT, env=env, text=True,
                                  stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=timeout)
        except subprocess.TimeoutExpired:
            return ("timeout", "", "")
    # A traceback names line numbers and addresses; its last line is enough.
    error = done.stderr.strip().splitlines()[-1:] if done.returncode else []
    return (done.returncode, normalize(done.stdout), normalize("\n".join(error)))


def examine(example, timeout):
    with tempfile.NamedTemporaryFile(suffix=".calls") as log:
        first = run(example, None, timeout, log.name)
        calls = collections.Counter()
        refusals = collections.Counter()
        for line in Path(log.name).read_text().splitlines():
            _, key, no = line.split("\t")
            calls[key] += 1
            refusals[key] += int(no)
    if first[0] != 0:
        return example.name, "BASELINE FAILS", f"exit {first[0]}: {first[2][:90]}", calls, refusals
    if run(example, None, timeout) != first:
        return example.name, "NOT REPEATABLE", "two unchanged runs differ", calls, refusals
    if not calls:
        return example.name, "NO NATIVE CALL", "", calls, refusals
    refusing = sorted(key for key, count in refusals.items() if count)
    if not refusing:
        return example.name, "NO REFUSAL", "", calls, refusals
    changed = [key for key in refusing + ["all"] if run(example, key, timeout) != first]
    if changed:
        return example.name, "SENSITIVE", "changes under: " + " ".join(changed), calls, refusals
    return example.name, "INSENSITIVE", "refusing: " + " ".join(refusing), calls, refusals


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("examples", nargs="*", type=Path)
    parser.add_argument("-j", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--write-known", action="store_true")
    args = parser.parse_args()
    examples = args.examples or sorted(p for p in (ROOT / "examples").glob("*.py") if p.name not in SKIP)
    with concurrent.futures.ThreadPoolExecutor(args.j) as pool:
        results = list(pool.map(lambda e: examine(e, args.timeout), examples))
    tally = collections.Counter()
    for name, verdict, note, calls, refusals in results:
        tally[verdict] += 1
        print(f"{name:42} {verdict:15} calls {sum(calls.values()):5} refused {sum(refusals.values()):4}  {note}")
    print()
    for verdict, count in sorted(tally.items()):
        print(f"{count:4} {verdict}")
    weak = {"INSENSITIVE", "NO REFUSAL", "NO NATIVE CALL", "BASELINE FAILS", "NOT REPEATABLE"}
    if args.write_known:
        lines = [f"{name}\t{verdict}" for name, verdict, *_ in results if verdict in weak]
        KNOWN.write_text("# Examples whose output does not depend on any native check refusing.\n"
                         "# Written by accept_mutation.py --write-known. Shorten it; never extend it by hand.\n"
                         + "\n".join(lines) + "\n")
        return 0
    known = set()
    if KNOWN.exists():
        known = {line.split("\t")[0] for line in KNOWN.read_text().splitlines() if line and line[0] != "#"}
    status = 0
    for name, verdict, *_ in results:
        if verdict in weak and name not in known:
            print(f"NEW: {name} is {verdict} and is not in {KNOWN.name}")
            status = 1
        if verdict == "SENSITIVE" and name in known:
            print(f"STALE: {name} is now SENSITIVE; delete it from {KNOWN.name}")
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
