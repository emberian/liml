"""Route addressed reads and checked witness offers through a trusted cluster."""

import argparse
import json
from pathlib import Path
import sys
from threading import Lock

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cluster.host import Worker


def local_member(world, database):
    vat = Path(__file__).with_name("vat.py")
    return {"argv": [sys.executable, str(vat), "--store", str(database), "--world", str(world)]}


class Mesh:
    """Member journals own pending calls and outcomes. The router can be restarted."""

    def __init__(self, members):
        if any(type(world) is not int or world < 0 for world in members):
            raise ValueError("member names must be natural world IDs")
        self.members = dict(members)
        self.workers = {}
        self.locks = {world: Lock() for world in members}
        self.closed = False

    def _send(self, world, request):
        if type(world) is not int or world not in self.members:
            raise ValueError("world has no configured member")
        # A member pipe has ordered replies without request IDs. Keep the
        # request paired with its reply while other worlds make progress.
        with self.locks[world]:
            if self.closed:
                raise ValueError("mesh is closed")
            if world not in self.workers:
                self.workers[world] = Worker(self.members[world])
            try:
                return self.workers[world].turn(request)
            except (OSError, RuntimeError):
                # The target may have committed. An explicit retry consults its journal.
                self.workers.pop(world).close()
                raise

    def invoke(self, world, request):
        if not isinstance(request, dict) or request.get("op") in (
                "deliver", "answer", "deliver-witness", "answer-witness", "recall-witness"):
            raise ValueError("use advance to answer an outstanding request")
        return self._send(world, request)

    def _obtain_witness(self, world, branch, question):
        if (not isinstance(question, dict)
                or (question.get("caller"), question.get("branch")) != (world, branch)):
            raise ValueError("owner emitted a witness question for another branch")
        offer = self._send(question["world"], {"op": "answer-witness", "question": question})
        if not isinstance(offer, dict) or offer.get("question") != question:
            raise ValueError("producer returned a witness offer for another question")
        return offer

    def send_witness(self, world, branch):
        """Start the call and retain its reply at the producer for later delivery."""
        step = self._send(world, {"op": "witness-question", "branch": branch})
        if step["op"] != "ask-witness":
            raise ValueError("branch did not issue a witness question")
        question = step["question"]
        self._obtain_witness(world, branch, question)
        return {key: question[key] for key in ("caller", "branch", "slot", "world")}

    def receive_witness(self, ticket):
        """A ticket addresses an issued reply, even after a router restart."""
        if not isinstance(ticket, dict) or set(ticket) != {"caller", "branch", "slot", "world"}:
            raise ValueError("expected a witness ticket")
        if not all(type(n) is int and n >= 0 for n in ticket.values()):
            raise ValueError("invalid witness ticket")
        caller, branch = ticket["caller"], ticket["branch"]
        offer = self._send(ticket["world"], {"op": "recall-witness", "caller": caller,
                                             "branch": branch, "slot": ticket["slot"]})
        if offer is None:
            raise ValueError("producer has no reply for this witness ticket")
        return self._send(caller, {"op": "deliver-witness", "branch": branch, "reply": offer})

    def advance(self, world, branch):
        step = self._send(world, {"op": "tick", "branch": branch})
        if step["op"] == "ask-witness":
            offer = self._obtain_witness(world, branch, step["question"])
            return self._send(world, {"op": "deliver-witness", "branch": branch, "reply": offer})
        if step["op"] != "ask":
            return step
        question = step["question"]
        if len(question) != 7 or question[:2] != [world, branch]:
            raise ValueError("owner emitted a question for another branch")
        statement = self._send(question[3], {"op": "answer", "question": question})
        delivery = self._send(world, {"op": "deliver", "branch": branch, "statement": statement})
        return {"op": "answered", "question": question, "statement": statement,
                "duplicate": delivery["duplicate"]}

    def close(self):
        self.closed = True
        for world, lock in self.locks.items():
            with lock:
                worker = self.workers.pop(world, None)
                if worker is not None:
                    worker.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("members", type=Path, help="JSON mapping world IDs to member process specs")
    args = parser.parse_args()
    with Mesh({int(k): v for k, v in json.loads(args.members.read_text()).items()}) as mesh:
        for line in sys.stdin:
            try:
                request = json.loads(line)
                op = request["op"]
                if op == "advance":
                    value = mesh.advance(request["world"], request["branch"])
                elif op == "invoke":
                    value = mesh.invoke(request["world"], request["request"])
                elif op == "send-witness":
                    value = mesh.send_witness(request["world"], request["branch"])
                elif op == "receive-witness":
                    value = mesh.receive_witness(request["ticket"])
                else:
                    raise ValueError("unknown router operation")
                response = {"ok": True, "value": value}
            except (ValueError, TypeError, KeyError, OSError, RuntimeError) as error:
                response = {"ok": False, "error": str(error)}
            print(json.dumps(response, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
