"""Park a transported live image, or resume its write with only the owner online."""
import argparse
import hashlib
import json
from pathlib import Path
import sqlite3
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from candle.common import replay
from examples import transport_witness as release
from runtime.mesh import Mesh


def json_file(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def expect(step, expected):
    if step["op"] != expected:
        raise ValueError(f"expected {expected}, received {step['op']}")


def capture(directory):
    """Finish the first residual, leaving the checked write suspended at its next instruction."""
    directory.mkdir(parents=True, exist_ok=False)
    members = release.members_at(directory)
    with Mesh(members) as mesh:
        origin = release.prepare(mesh, resident_itinerary=(release.HISTORY, release.HISTORY + 1))
    with Mesh({release.RELEASE: members[release.RELEASE]}) as owner:
        expect(owner.advance(release.RELEASE, release.BUILDER), "refoliate")
        expect(owner.advance(release.RELEASE, release.BUILDER), "witness-transported")
        regraded = release.fill(owner)
    with Mesh(members) as mesh:
        release.extend(mesh, release.HISTORY + 1)
        expect(mesh.advance(release.RELEASE, release.BUILDER), "refoliate")
        ticket = mesh.send_witness(release.RELEASE, release.BUILDER)
    with Mesh(members) as mesh:
        expect(mesh.receive_witness(ticket), "witness-filled")
        current = release.fill(mesh)
        branch = release.state(mesh)

    # The registry owns this table. Read its actual accepted requests after
    # shutdown, independently of the owner's journal of witness requests.
    uri = (directory / f"{release.REGISTRY}.sqlite").resolve().as_uri() + "?mode=ro"
    with sqlite3.connect(uri, uri=True) as registry:
        replies = registry.execute("SELECT reply FROM witness_answers WHERE caller=? AND branch=? "
                                   "ORDER BY CAST(slot AS INTEGER)",
                                   (str(release.RELEASE), str(release.BUILDER))).fetchall()
    questions = [json.loads(row[0])["question"] for row in replies]
    claim = current.get("claim", current["question"]["claim"])
    certificate = {"witness": current["witness"], "proof": current["proof"]}
    event = replay(claim["scope"], claim["cases"], certificate["witness"], certificate["proof"])
    digest = hashlib.sha256(event).hexdigest()
    if digest != current["event_sha256"]:
        raise ValueError("standalone replay differs from the admitted theorem")
    report = {
        "owner": release.RELEASE, "branch": release.BUILDER, "witness": current["witness"],
        "continuation": branch["program"][branch["pc"]],
        "origin_theorem": origin["event_sha256"], "clock_theorem": regraded["event_sha256"],
        "current_theorem": digest,
        "registry_questions": [{"slot": q["slot"], "candidate": q.get("candidate"),
                                "events": [row[0] for row in q["claim"]["cases"]]}
                               for q in questions],
    }
    json_file(directory / "claim.json", claim)
    json_file(directory / "certificate.json", certificate)
    json_file(directory / "registry-questions.json", questions)
    (directory / "witness.event").write_bytes(event)
    json_file(directory / "checkpoint.json", report)
    return report


def resume(directory):
    """Regrade again and commit once. This mesh has no route to a witness provider."""
    manifest = json.loads((directory / "checkpoint.json").read_text(encoding="utf-8"))
    if not (directory / f"{release.RELEASE}.sqlite").is_file():
        raise ValueError("the parked owner journal is missing")
    members = release.members_at(directory)
    with Mesh({release.RELEASE: members[release.RELEASE]}) as owner:
        state = release.state(owner)
        outcome = state["proposal"].get("outcome")
        if outcome is None:
            # A repeated invocation can find the regrade or its derived
            # certificate already journaled while the write is still pending.
            release.refoliate(owner, 42, release.HISTORY + 1, clock=3)
            step = owner.advance(release.RELEASE, release.BUILDER)
            if step["op"] == "witness-transported":
                step = owner.advance(release.RELEASE, release.BUILDER)
            expect(step, "regraft")
            outcome = step
        expect(outcome, "regraft")
        if outcome["target"]["value"] != manifest["witness"]:
            raise ValueError("stored outcome belongs to a different demonstration")
        return {"target": outcome["target"], "theorem": release.fill(owner)["event_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["capture", "resume"])
    parser.add_argument("directory", type=Path)
    options = parser.parse_args()
    print(json.dumps((capture if options.action == "capture" else resume)(options.directory), indent=2))
