"""Open a finite clock on a larger roster and follow a reply-selected inverse."""
from contextlib import closing
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.word_worker import WordWorker
from calculus.check import check
from examples.scoped_operation import call, var
from runtime import finite_clock_readback as readback, json_words
from runtime.language import NativeKernel
from runtime.operation_program import OperationCursor, OperationProgram
from runtime.presented_clock import PresentedClock
from runtime.resident import Store


# Stable occurrence names. The fourth receiving occurrence initially reads
# the same source occurrence as the second one.
SOURCE = (41, 53, 89)
RECEIVER = (401, 509, 683, 887)
INITIAL = [0, 1, 2, 1]
PREFIX = [1]
READ_PERMIT = [29, 87, 41]
GENERATORS = (17, 23)
LEG = ("Pair", "Nat", "Bool")


def client():
    def leg(name, inverse):
        return {"pair": [name, inverse]}

    next_leg = {"if": [{"eq": [var("first"), 89]}, leg(17, True), leg(23, False)]}
    body = call("read", leg(23, False), "first",
                call("read", next_leg, "last", {"return": {"pair": [var("first"), var("last")]}}))
    return OperationProgram.compile({}, {"read": (LEG, "Nat")}, ("Pair", "Nat", "Nat"), body)


def letter(call):
    name, inverse = call.argument
    if call.operation != "read" or name not in GENERATORS:
        raise ValueError("unknown physical clock request")
    g = GENERATORS.index(name) + 1
    return -g if inverse else g


def observe(store, name):
    with store.transaction(read=True):
        cut = store.dispatch({"op": "growth-cut"})
        reply = check({"op": "run", "context": [], "facts": cut["facts"], "type": "Nat",
                       "quote": {"context": ["Nat"], "type": "Nat",
                                 "term": {"let": [{"known": READ_PERMIT}, {"var": 1}]}},
                       "arguments": [{"lit": name}]}, kernel=store.kernel)
    answer = {k: reply[k] for k in ("accepted", "value") if k in reply}
    return {"cut": cut["version"], **answer}


def commuted_fork(worker, store, source, receiver, opening, d, cursor):
    g = letter(cursor.call)
    # Change only the order of the *receiving* legs. This is typed even
    # when the receiver has more occurrences than the source.
    wrong = readback.propose(source, receiver, INITIAL, [*PREFIX, g], [g, *PREFIX])
    if readback.admits(worker, source, receiver, opening, wrong, [g], [g]):
        raise ValueError("the commuted table unexpectedly satisfied the physical square")
    hypothetical = observe(store, SOURCE[wrong[d]])
    fork = cursor.resume(store.kernel, hypothetical["value"])
    return {"proposed_readback": [SOURCE[s] for s in wrong], "admitted": False, "receiving_name": RECEIVER[d],
            "hypothetical_reply": hypothetical, "would_ask": list(fork.call.argument)}


def play(worker, store, program, source, receiver=None, *, revoke=False):
    # The archived leg was generator 17. The public client opens after it.
    start = 1
    receipt = None
    if receiver is None:
        d = readback.follow(worker, source, INITIAL[start], PREFIX)
    else:
        d = readback.follow(worker, receiver, start, PREFIX)
        receipt = readback.advance(worker, source, receiver, INITIAL, PREFIX, PREFIX)

    with store.transaction():
        store.dispatch({"op": "growth-cut", "version": 0, "facts": [READ_PERMIT]})
    cursor = program.cursor(store.kernel, {})
    public = {"journal": []}
    diagnostic = None
    while isinstance(cursor, OperationCursor):
        g = letter(cursor.call)
        if public["journal"]:
            with store.transaction():
                store.dispatch({"op": "growth-cut", "version": 1, "facts": [] if revoke else [READ_PERMIT]})
        if receiver is None:
            d = readback.follow(worker, source, d, [g])
            s = d
        else:
            d = readback.follow(worker, receiver, d, [g])
            if not public["journal"] and not revoke:
                diagnostic = commuted_fork(worker, store, source, receiver, receipt, d, cursor)
            receipt = readback.advance(worker, source, receiver, receipt, [g], [g])
            s = receipt[d]
        reply = observe(store, SOURCE[s])
        public["journal"].append({"request": list(cursor.call.argument), "reply": reply})
        if not reply["accepted"]:
            public["status"] = "refused"
            break
        cursor = cursor.resume(store.kernel, reply["value"])
    else:
        public.update(status="returned", value=list(cursor.value))
    return public, diagnostic


def run():
    source = PresentedClock(len(SOURCE), [[1, 2, 0], [1, 0, 2]], [])
    receiver = PresentedClock(len(RECEIVER), [[1, 2, 0, 3], [2, 1, 3, 0]], [])
    declaration = client().source()
    with WordWorker("clockPartitionWorker", "CLOCK_PARTITION_WORKER", [37, 1]) as worker:
        def at(clock=None, *, revoke=False):
            with closing(Store(":memory:", 7 if clock is None else 8, NativeKernel())) as store:
                return play(worker, store, OperationProgram.from_source(declaration), source, clock, revoke=revoke)

        direct, _ = at()
        carried, commuted = at(receiver)
        revoked_source, _ = at(revoke=True)
        revoked, _ = at(receiver, revoke=True)
    assert direct == carried and direct["value"] == [89, 53]
    assert carried["journal"][1]["request"] == [17, True]
    assert (commuted["receiving_name"], commuted["hypothetical_reply"]["value"]) == (887, 53)
    assert commuted["would_ask"] == [23, False]
    assert revoked == revoked_source and revoked["status"] == "refused"
    assert revoked["journal"][-1] == {"request": [17, True], "reply": {"cut": 2, "accepted": False}}
    return {"source_occurrences": list(SOURCE), "receiving_occurrences": list(RECEIVER),
            "initial_readback": [SOURCE[s] for s in INITIAL], "opened_after": [17, False],
            "carried": carried, "commuted": commuted, "revoked": revoked}


if __name__ == "__main__":
    print(json_words.dumps(run(), indent=2))
