"""Run two demos on the shipped worker and on the build that accepts every check.

    python3 tests/always_accept.py [--record DIR] [--before DIR]

The lax build is the same program with `lax = T` in ws_step: it admits every
envelope, restore, guarded write and custody turn. A demo whose output is the
same on both builds does not depend on any decision the worker makes, so this
script exits nonzero when that happens. --record saves what each run printed.
--before compares the shipped run with DIR/main-<demo>.out, the output of the
same demo before the worker owned the state.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cake.replay import native_worker
from runtime import json_words

DEMOS = ("reactive_view", "membrane_interaction")


def run(demo, worker):
    env = dict(os.environ, LIVE_STATE_WORKER=str(worker))
    done = subprocess.run([sys.executable, "-B", str(ROOT / "examples" / f"{demo}.py")],
                          env=env, capture_output=True, text=True, timeout=600)
    return done.returncode, done.stdout, done.stderr


def describe(code, out, err):
    """A printed result as fields, or the exception that ended the run."""
    if code == 0:
        return json_words.loads(out)
    lines = err.strip().splitlines()
    return {"exit": code, "exception": lines[-1] if lines else ""}


def differing(shipped, lax):
    return {field: {"shipped": shipped.get(field), "lax": lax.get(field)}
            for field in dict.fromkeys((*shipped, *lax)) if shipped.get(field) != lax.get(field)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--shipped", help="worker executable (default: link cake/generated/liveState-*.S.gz)")
    parser.add_argument("--lax", help="lax executable (default: link cake/generated/liveStateLax-*.S.gz)")
    parser.add_argument("--record", type=Path, help="directory that receives every run's output")
    parser.add_argument("--before", type=Path, help="directory holding main-<demo>.out from before the change")
    args = parser.parse_args()
    shipped_worker = args.shipped or native_worker("liveStateWorker")
    lax_worker = args.lax or native_worker("liveStateLaxWorker")
    failed = False
    for demo in DEMOS:
        shipped, lax = run(demo, shipped_worker), run(demo, lax_worker)
        if args.record:
            args.record.mkdir(parents=True, exist_ok=True)
            for label, (code, out, err) in (("shipped", shipped), ("lax", lax)):
                (args.record / f"{demo}.{label}.out").write_text(out)
                (args.record / f"{demo}.{label}.err").write_text(f"exit {code}\n{err}")
        if shipped[0] != 0:
            failed = True
            print(f"{demo}: FAILED on the shipped worker: {describe(*shipped)['exception']}")
        fields = differing(describe(*shipped), describe(*lax))
        if fields:
            print(f"{demo}: the lax worker changes {', '.join(fields)}")
            print(json_words.dumps(fields, indent=2))
        else:
            failed = True
            print(f"{demo}: UNCHANGED under the lax worker. No decision of the worker reaches this output.")
        if args.before:
            before = (args.before / f"main-{demo}.out").read_text()
            same = shipped[0] == 0 and shipped[1] == before
            failed = failed or not same
            print(f"{demo}: shipped output is {'identical to' if same else 'DIFFERENT from'} the output before the change")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
