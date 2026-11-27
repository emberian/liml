"""Compare the native worker's text protocol to independent HOL4 evaluations."""

import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]

# Newest event first. For settle, the two 9s separate the expected history,
# receipt history and trail. These are inputs only: HOL supplies every answer.
CHOOSE = (2, 1, 0, 4)  # tip, first, home, if-arrival
CROSSED = (2, 1, 1, 9, 2, 1, 1, 9, 2, 0, 1)
QUESTION = (10, 2, 0, 20, 7, 3, 13)
STATEMENT = (*QUESTION, 41)
PACKETS = {
    "empty packet": (),
    "truncated header": (2, 0),
    "empty history": (0, 1, 1),
    "candidates after growth and swap": (0, 0, 1, 2, 1),
    "second growth": (0, 0, 0, 2, 2),
    "invalid opcode": (0, 2, 0),
    "event exceeding a machine word": (0, 0, 0, (1 << 64) + 2),
    "issue arrival": (1, 0, 1, 2, 2, 1),
    "unreachable arrival": (1, 1, 1, 2, 0),
    "invalid target": (1, 0, 0, 3, 1),
    "settle old address": (2, 1, 1, 9, 9),
    "settle arrival": (2, 0, 1, 2, 1, 9, 2, 1, 9, 2, 0),
    "continuation reads route": (2, 1, 0, 2, 1, 1, 9, 2, 1, 1, 9, 2, 0, 1),
    "forged trail": (2, 1, 0, 2, 1, 1, 9, 2, 1, 1, 9, 2, 0, 0),
    "wrong history": (2, 0, 0, 1, 9, 0, 9, 1),
    "missing delimiter": (2, 0, 1, 9),
    "surplus delimiter": (2, 0, 1, 9, 9, 9),
    "spent continuation": (3, 0, 0, 9, 9),
    "validate program": (4, 0, 0, *CHOOSE),
    "stack underflow": (4, 0, 0, 4),
    "invalid instruction": (4, 0, 0, 7),
    "program on crossed route": (5, 0, 0, *CHOOSE, 9, *CROSSED),
    "program on straight route": (5, 0, 0, *CHOOSE, 9, 2, 0, 0, 9, 2, 0, 0, 9, 2, 0, 0),
    "spent program": (6, 0, 0, *CHOOSE, 9, *CROSSED),
    "admit addressed statement": (7, *QUESTION, *STATEMENT),
    "same answer at another root": (7, *QUESTION, 10, 2, 0, 20, 8, 3, 13, 41),
    "extra answer field": (7, *QUESTION, *STATEMENT, 0),
    "query result plus literal": (8, 1, *STATEMENT, 1, 0, 7, 0, 3, 2),
    "select the originating world": (8, 1, *STATEMENT, 1, 0, 7, 0, 41, 3,
                                    1, 0, 3, 0, 99, 4),
    "unavailable evidence row": (8, 1, *STATEMENT, 1, 1, 7),
    "trailing stack value": (8, 0, 0, 8, 0, 9),
    "truncated statement table": (8, 2, *STATEMENT),
    "unknown command": (9, 0, 1),
}


def run(command, input_text):
    process = subprocess.run(command, cwd=ROOT, input=input_text, text=True,
                             capture_output=True, timeout=60)
    if process.returncode:
        raise SystemExit(f"{command[0]} failed:\n{process.stdout}{process.stderr}")
    return process.stdout


def main():
    hol = os.environ.get("HOL") or (
        str(Path(os.environ["HOLDIR"]) / "bin/hol") if "HOLDIR" in os.environ else "hol"
    )
    kernel = os.environ.get("VAT_KERNEL", str(ROOT / "cake/vat-worker"))
    if "CAKEMLDIR" not in os.environ:
        raise SystemExit("Set CAKEMLDIR to the CakeML checkout used to build vatWireTheory.")
    heap = Path(os.environ["CAKEMLDIR"]) / "misc/cakeml-heap"
    lines = [" ".join(map(str, tokens)) for tokens in PACKETS.values()]
    output = run([hol, "run", "-q", "-b", str(heap), "tests/eval_wire.sml"],
                 "\n".join(lines) + "\n")
    prefix = "VAT_WIRE "
    expected = [line[len(prefix):].split() for line in output.splitlines() if line.startswith(prefix)]
    if len(expected) != len(PACKETS):
        raise SystemExit(f"HOL produced {len(expected)} answers for {len(PACKETS)} packets:\n{output}")

    for (name, tokens), oracle in zip(PACKETS.items(), expected):
        # The adapter accepts leading zeroes and varied whitespace.
        payload = "\t " + "\n ".join(f"{n:02d}" for n in tokens) + " \n"
        actual = run([kernel], payload).split()
        if actual != oracle:
            raise SystemExit(f"{name} {tokens}: worker {actual}, HOL {oracle}")

    # These texts cannot denote packets in the worker's natural-number alphabet.
    # Keep the adapter check outside the comparison on HOL natural lists.
    for payload in ("+0 0 0", "-0 0 0", "0 0 0x"):
        if run([kernel], payload).split() != ["2"]:
            raise SystemExit(f"worker accepted invalid text {payload!r}")

    print(f"{len(PACKETS)} responses agree with HOL4 vat_wire; 3 invalid texts rejected.")


if __name__ == "__main__":
    main()
