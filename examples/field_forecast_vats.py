"""Ask another vat what a regrafted field will return, then enforce that forecast on the next turn."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import field_regraft_vats as regraft
from examples.capsule_handoff import expect, members
from runtime import json_words
from runtime.mesh import Mesh


OWNER, PROVIDER = regraft.OWNER, regraft.TARGET_ISSUER
GOOD, WRONG, REMOTE = regraft.CHILD, 37, 51
FIELD_ROOT, GOOD_ROOT, WRONG_ROOT = 110, 111, 112
TARGET_REPLY_FACT = [2, 13, regraft.TARGET_REPLY]
SLOTS = [{"lit": 9}]
OTHER_SLOTS = [{"add": [{"lit": 9}, {"lit": 0}]}]
PROOF = {"uniform": {"seed": [0], "branches": []}}
EVENT = {"result": {"type": "Nat", "value": 83}}
TARGET = {"read": {
    "as": "reading", "type": "Nat",
    "then": {"read": {"as": "choice", "type": "Nat", "then": {
        "return": {"type": "Nat", "term": {"add": [{"var": "reading"}, {"var": "choice"}]}}
    }}}
}}


def guard(branch, root):
    return {"op": "guard-field-forecast", "branch": branch, "revision": 1,
            "arity": 1, "slots": SLOTS, "event": EVENT, "provider": {"world": PROVIDER, "root": root}}


def submit(mesh, branch, value):
    return mesh.invoke(OWNER, {"op": "supply-field", "branch": branch, "revision": 1, "value": value})


def revoked_turn(mesh):
    blocked = expect(submit(mesh, GOOD, 9), "conversion-blocked", accepted=False, revision=1)
    expect(blocked["cause"], "missing-facts", missing_facts=[TARGET_REPLY_FACT])
    return blocked


def capture(directory):
    old, target, _ = regraft.prepare(directory)
    with Mesh(members(directory, (OWNER, PROVIDER))) as mesh:
        regraft.replace_facts(mesh, PROVIDER, grant=[[0, 13, 100], [2, 13, regraft.TARGET_REPLY]])
        op = regraft.regraft_request()
        for branch in (GOOD, WRONG):
            opened = expect(mesh.invoke(OWNER, dict(op, branch=branch, schema=TARGET)), "awaiting-field",
                            revision=1, mapped_fields=[74], received_fields=[74], address=["nat"])
        installed = expect(mesh.carry_fields(OWNER, GOOD, FIELD_ROOT, PROVIDER, REMOTE), "installed", revision=1)
        expect(installed["decision"], "awaiting-field", archive=opened["archive"])
        # Both slot programs predict 83 on the same frame. The receiving vat
        # chose literal 9 and retains the syntax of that particular experiment.
        for root, slots in ((GOOD_ROOT, SLOTS), (WRONG_ROOT, OTHER_SLOTS)):
            claim = {"op": "verify-framed-future", "branch": REMOTE, "revision": 1,
                     "arity": 1, "slots": slots, "certificate": PROOF}
            proof = expect(mesh.invoke(PROVIDER, claim), "uniform", descriptor={"event": EVENT, "unpaid": []})
            expect(mesh.invoke(OWNER, {"op": "verify-framed-future", "archive": proof["archive"]}),
                   "uniform", descriptor={"event": EVENT, "unpaid": []})
            mesh.invoke(PROVIDER, {"op": "publish-field-forecast", "root": root, "field": opened["archive"],
                        "arity": 1, "slots": slots, "event": EVENT, "certificate": PROOF})

        control = expect(mesh.invoke(PROVIDER, {"op": "supply-field", "branch": REMOTE, "revision": 1,
                                                "value": 0}), "returned", value=74, received_fields=[74, 0])

        for branch, root in ((WRONG, WRONG_ROOT), (GOOD, GOOD_ROOT)):
            expect(mesh.invoke(OWNER, guard(branch, root)), "guarded")
        pending = expect(submit(mesh, GOOD, 9), "awaiting-forecast")
        wrong = expect(mesh.receive_field_forecast(mesh.send_field_forecast(OWNER, WRONG)), "no-offer")
        admitted = expect(mesh.receive_field_forecast(mesh.send_field_forecast(OWNER, GOOD)), "forecast-admitted")
        off_path = expect(submit(mesh, GOOD, 0), "forecast-input-mismatch", supplied=0, expected=9)
        regraft.replace_facts(mesh, OWNER, revoke=[TARGET_REPLY_FACT])
        blocked = revoked_turn(mesh)
        for branch in (GOOD, WRONG):
            state = mesh.invoke(OWNER, {"op": "inspect", "branch": branch})
            if state["revision"] != 1 or state["completed"] is not None:
                raise ValueError("an unadmitted turn advanced a field branch")
    return {"clocks": [old["clock"], target["clock_code"]], "readings": [47, 74],
            "forecast": EVENT, "pending": pending["status"], "wrong_experiment": wrong["status"],
            "delivered": admitted["status"], "off_experiment_turn": off_path["status"],
            "control_turn": {"choice": 0, "returned": control["value"]}, "revoked": blocked["status"]}


def resume(directory):
    if not (directory / f"{OWNER}.sqlite").is_file():
        raise ValueError("resume needs the field owner's journal")
    with Mesh(members(directory, (OWNER,))) as mesh:
        blocked = revoked_turn(mesh)
        regraft.replace_facts(mesh, OWNER, grant=[TARGET_REPLY_FACT])
        settled = expect(submit(mesh, GOOD, 9), "returned", revision=2, value=83, received_fields=[74, 9])
        regraft.replace_facts(mesh, OWNER, revoke=[TARGET_REPLY_FACT])
        replayed = expect(submit(mesh, GOOD, 9), "returned", duplicate=True, value=83)
        try:
            submit(mesh, GOOD, 0)
        except ValueError as error:
            if "field revision already consumed" not in str(error):
                raise
        else:
            raise ValueError("an old revision accepted a different choice")
        state = mesh.invoke(OWNER, {"op": "inspect", "branch": GOOD})
        audit = mesh.invoke(OWNER, {"op": "field-history", "branch": GOOD})
        record, = state["forecast_receipts"]
        question = record["guard"]["question"]
        if ((question["world"], question["root"], question["branch"], question["revision"]) !=
                (PROVIDER, GOOD_ROOT, GOOD, 1) or record["filling"] != [9] or record["projected"] != [9]
                or question["slots"] != SLOTS or question["event"] != EVENT
                or audit["completed"]["value"] != 83 or audit["revision"] != 2):
            raise ValueError("the audited settlement does not reproduce the addressed experiment")
        if sum(event["op"] == "fields-return" for event in state["events"]) != 1:
            raise ValueError("the owner's journal must contain exactly one settlement")
    return {"after_restart": blocked["status"], "settled": settled["value"], "revision": settled["revision"],
            "duplicate": replayed["duplicate"], "stale_choice_refused": True,
            "source_pin": [question["world"], question["root"]], "audited_projection": record["projected"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--capture", type=Path, help="pin the donor's forecast and revoke its receiving evidence")
    mode.add_argument("--resume", type=Path, help="restore evidence and settle with only the field owner online")
    mode.add_argument("--directory", type=Path, help="run both phases and keep the vat journals")
    args = parser.parse_args()
    if args.capture:
        result = capture(args.capture)
    elif args.resume:
        result = resume(args.resume)
    elif args.directory:
        result = {"capture": capture(args.directory), "resume": resume(args.directory)}
    else:
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            result = {"capture": capture(directory), "resume": resume(directory)}
    print(json_words.dumps(result, indent=2))


if __name__ == "__main__":
    main()
