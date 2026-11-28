"""Save a signed clock itinerary at one cut and reopen it in a growing reply fiber."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from calculus.check import load
from calculus.circle_transport import check
from runtime import json_words


def result(op, name, **inputs):
    judged = check({"op": op, **inputs})
    if not judged["accepted"]:
        raise ValueError(f"worker refused {op} on {inputs}")
    return judged[name]


def capture(path):
    frame = result("suspend", "frame", case="old", input=5, path=[2, -1], cut=1)
    with path.open("x", encoding="utf-8") as checkpoint:
        checkpoint.write(json_words.dumps(frame, indent=2) + "\n")
    return frame


def resume(path):
    saved = load(path)
    if not check({"op": "verify", "frame": saved})["accepted"]:
        raise ValueError("worker rejected the saved cut")
    if (saved["case"], saved["input"], saved["path"], saved["cut"]) != ("old", 5, [2, -1], 1):
        raise ValueError("this example starts after the first turn of [2, -1], from old ticket 5")

    retained = result("advance", "frame", frame=saved, cut=2)
    fresh_cut = result("reframe", "frame", frame=saved, case="grown", cut=1)
    fresh = result("advance", "frame", frame=fresh_cut, cut=2)
    if fresh != result("reframe", "frame", frame=saved, case="grown", cut=2):
        raise ValueError("moving the cut and continuing disagreed with the single reframe")

    # Appending an authored turn after relocation must match extending the
    # original checkpoint directly in the receiving family.
    extended = result("extend", "frame", frame=fresh, case="grown", extra=[3])
    if extended["path"] != [2, -1, 3] or extended["trace"] != [3, 4, 1]:
        raise ValueError("appended turn did not run from the transported tip")
    if extended != result("extend", "frame", frame=saved, case="grown", extra=[3]):
        raise ValueError("extending the relocated frame changed its recorded itinerary")

    # Equal total winding gives equal final tickets. The intermediate cuts
    # can nevertheless issue different tickets to a suspended continuation.
    reordered = result("suspend", "frame", case="old", input=5, path=[-1, 2], cut=2)
    if (retained["trace"], reordered["trace"], fresh["trace"]) != ([7, 6], [4, 6], [3, 4]):
        raise ValueError("worker lost the itinerary or the receiving fiber action")

    # The final ticket below is right. Its first warrant was copied from the
    # old strand. A check of only the endpoint would accept the fabricated trace.
    mixed = dict(fresh, trace=[retained["trace"][0], fresh["trace"][-1]])
    mixed_accepted = check({"op": "verify", "frame": mixed})["accepted"]
    if mixed_accepted:
        raise ValueError("worker accepted an old warrant inside the fresh trace")

    # Modulus zero asks for exact ticket equality at each cut.
    cuts = [0, 1, 2]
    losses = {str(m): result("losses", "losses", frame=retained, case="grown", modulus=m, cuts=cuts)
              for m in (0, 2, 4)}
    if losses != {"0": [1, 2], "2": [], "4": [2]}:
        raise ValueError("residue disagreement disagreed with the two recorded traces")

    return {
        "saved_cut": saved,
        "retained_old_trace": retained["trace"],
        "fresh_trace_at_saved_cut": fresh_cut["trace"],
        "fresh_trace_at_final_cut": fresh["trace"],
        "extended_fresh": {"itinerary": extended["path"], "trace": extended["trace"]},
        "reordered_old": {"itinerary": reordered["path"], "trace": reordered["trace"]},
        "mixed_trace": {"claimed": mixed["trace"], "accepted": mixed_accepted},
        "cuts_with_changed_residue_by_modulus": losses,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action")
    for action in ("capture", "resume"):
        commands.add_parser(action).add_argument("checkpoint", type=Path)
    args = parser.parse_args()
    if args.action == "capture":
        report = capture(args.checkpoint)
    elif args.action == "resume":
        report = resume(args.checkpoint)
    else:
        with TemporaryDirectory() as directory:
            path = Path(directory) / "cut.json"
            capture(path)
            report = resume(path)
    print(json_words.dumps(report, indent=2))


if __name__ == "__main__":
    main()
