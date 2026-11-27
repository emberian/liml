"""Compare the native worker's text protocol to independent HOL4 evaluations."""

import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]

# Newest event first. For settle, the two 9s separate the expected history,
# receipt history and trail.
CHOOSE = (2, 1, 0, 4)  # tip, first, home, if-arrival
CROSSED = (2, 1, 1, 9, 2, 1, 1, 9, 2, 0, 1)
QUESTION = (10, 2, 0, 20, 7, 3, 13)
STATEMENT = (*QUESTION, 41)
RANKS = (3, 3, 2, 1, 1, 2, 0, 0)
EDGES = (0, 1, 0, 2, 1, 3, 2, 3)
DEMAND = STATEMENT[3:]
CATALOG = tuple(n for event in (0, 1, 2, 3) for n in (event, 7, *DEMAND))
TOKEN = (10, 2, 51, 1)
CLASS_OFFERS = (11, 3, 11, 17, 23, 12, 3, 13, 17, 23)
MERGED_RANKS = (0, 0, 1, 1, 2, 1, 3, 3)
# Complete archived contracts have an identity and an ordered list of offers.
# In each successful reply, one bit per target says which exact rows survive.
OLD_CASE = (11, 2, 17, 23)
NEW_CASE = (12, 1, 17)
TRANSPORT_EXAMPLES = {
    "clock change with identical contracts":
        ((16, 17, 1, 1, *OLD_CASE, *OLD_CASE), (1, 1)),
    "grown fiber with only the new case outstanding":
        ((16, 17, 1, 2, *OLD_CASE, *NEW_CASE, *OLD_CASE), (1, 0, 1)),
    "reappearing archived case after a shrink":
        ((16, 17, 2, 1, *OLD_CASE, *NEW_CASE, *OLD_CASE), (1, 1)),
    "same case identity with reordered offers":
        ((16, 17, 1, 1, *OLD_CASE, 11, 2, 23, 17), (1, 0)),
    "removed all targets":
        ((16, 17, 1, 0, *OLD_CASE), (1,)),
    "archived witness invalid even for empty target":
        ((16, 9, 1, 0, *OLD_CASE), (0,)),
    "surplus data after valid transport":
        ((16, 17, 1, 1, *OLD_CASE, *OLD_CASE, 0), (2,)),
}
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
    "resident clock cut on diamond": (9, 1, 4, 4, *RANKS, *EDGES),
    "clock violates a parent edge": (9, 0, 2, 1, 10, 0, 11, 0, 10, 11),
    "admitted and wrong-root demands": (10, 2, 1, *DEMAND, 20, 8, 3, 13, 41, *STATEMENT),
    "old token after new grant": (11, *TOKEN, 10, 2, 51, 3, 1, 4, 4, 1),
    "universal at an empty cut": (12, 0, *TOKEN, *TOKEN, 1, 4, 4, 0, 0),
    "existential at an empty cut": (12, 1, *TOKEN, *TOKEN, 1, 4, 4, 0, 0),
    "revoked with a complete current fiber": (12, 0, *TOKEN, 10, 2, 51, 2, 0, 4, 4,
                                              1, 1, *DEMAND, *STATEMENT),
    "finite catalog at a cut": (13, 0, 1, 7, 4, 4, 4, *RANKS, *EDGES, *CATALOG),
    "finite catalog on a leaf": (13, 1, 1, 7, 4, 4, 4, *RANKS, *EDGES, *CATALOG),
    "missing catalog member beyond cut": (13, 0, 1, 7, 4, 4, 3, *RANKS, *EDGES, *CATALOG[:-7]),
    "truncated clock header": (9, 0, 1),
    "common witness in both current cases": (14, 17, 2, 2, 50, 3, 50, 3, 2, *CLASS_OFFERS),
    "only the first case supports the witness": (14, 11, 2, 2, 50, 3, 50, 3, 2, *CLASS_OFFERS),
    "changed cut with still-admissible witness": (14, 17, 2, 2, 50, 2, 50, 3, 2, *CLASS_OFFERS),
    "hidden anchor has no witness": (14, 17, 0, 0, 0),
    "truncated member offer": (14, 17, 0, 0, 1, 11, 3, 17),
    "separate rank classes at a fixed cut": (15, 1, 0, 3, 7, 4, 4, 4, *RANKS, *EDGES, *CATALOG),
    "merged rank classes at the same cut": (15, 1, 0, 3, 7, 4, 4, 4, *MERGED_RANKS, *EDGES, *CATALOG),
    "anchor outside the requested group": (15, 1, 0, 3, 8, 4, 4, 4, *MERGED_RANKS, *EDGES, *CATALOG),
    **{name: words for name, (words, _) in TRANSPORT_EXAMPLES.items()},
    "unknown command": (99, 0, 1),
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
        if name in TRANSPORT_EXAMPLES:
            expected_reply = TRANSPORT_EXAMPLES[name][1]
            if tuple(map(int, oracle)) != expected_reply:
                raise SystemExit(f"{name}: HOL returned {oracle}, expected {expected_reply}")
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
