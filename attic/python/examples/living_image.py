"""Fork one suspended address program, carry both branches, and resume after a handoff."""

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run_demo(host):
    def request(op, **fields):
        host.stdin.write(json.dumps({"op": op, **fields}) + "\n")
        host.stdin.flush()
        reply = json.loads(host.stdout.readline())
        if not reply["ok"]:
            raise RuntimeError(reply["error"])
        return reply["value"]

    def send(ref, op, **fields):
        return request("send", vat=ref, turn={"op": op, **fields})

    # If the target is Arrival, return the first address visited. Otherwise
    # return the captured home address. 'if-arrival' consumes test, then, else.
    code = ["tip", "first", "home", "if-arrival"]
    parent = request("spawn", member="west", code=code, slot="lhs")
    original = send(parent, "snapshot")
    print("Suspended on west:", original)

    for label, prefix in [("straight", ["idle", "idle"]), ("crossed", ["swap", "swap"])]:
        child = request("fork", vat=parent, member="west")
        for event in prefix:
            send(child, "step", event=event)
        old_fiber = send(child, "candidates")
        send(child, "step", event="grow")
        grown_fiber = send(child, "candidates")
        carry = send(child, "issue", target="arrival")
        location = request("move", vat=child, member="east", if_generation=0)
        result = send(child, "resume", receipt=carry)
        print(f"{label:8} fiber {old_fiber} -> {grown_fiber}; "
              f"resume on {location['member']} via {child}: {result}")

    if send(parent, "snapshot") != original:
        raise RuntimeError("fork modified the original image")
    print("Parent on west still waiting at its original image.")


if __name__ == "__main__":
    # Optional members.json redirects either member to an installed remote runtime.
    with subprocess.Popen([sys.executable, str(ROOT / "cluster/host.py"), *sys.argv[1:]],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, encoding="utf-8") as coordinator:
        try:
            run_demo(coordinator)
        finally:
            coordinator.stdin.close()
