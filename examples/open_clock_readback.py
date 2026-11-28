"""Resume an adaptive clock client across a fiber change using one signed gap.

The three worker calls in update_gap and the final restoration implement
ctqr_worker_step. The physical ticket and the client's public request
journal belong to the ongoing run; only the gap belongs to the adapter.
"""
from contextlib import closing
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from calculus.circle_readback import _observe
from calculus.circle_transport import check
from examples.circle_transport import result
from runtime import json_words
from runtime.language import NativeKernel
from runtime.operation_program import OperationCursor, OperationProgram
from runtime.resident import Store


SIGNED = ("Pair", "Bool", "Nat")
SEGMENT = ("Pair", SIGNED, SIGNED)
SIGN_FACT = [13, 50, 88]
PAYLOAD_FACT = [13, 51, 89]


def client():
    def turn(n):
        return {"pair": [n < 0, -n - 1 if n < 0 else n]}

    def segment(a, b):
        return {"pair": [turn(a), turn(b)]}

    tag = {"param": "tag"}
    next_segment = {"if": [{"eq": [tag, 1]}, segment(7, -1), segment(-2, 0)]}
    second = {"perform": {"op": "payload", "arg": next_segment, "bind": "last",
                          "then": {"return": {"pair": [tag, {"param": "last"}]}}}}
    first = {"perform": {"op": "sign", "arg": segment(-4, 1), "bind": "tag", "then": second}}
    return OperationProgram.compile({}, {"sign": (SEGMENT, "Nat"), "payload": (SEGMENT, "Nat")},
                                    ("Pair", "Nat", "Nat"), first)


def move(law, ticket, path):
    return result("apply", "value", case=law, input=ticket, path=path)


def update_gap(source, receiver, gap, path):
    inverse = result("reverse", "path", path=path)
    return move(source, move(receiver, gap, inverse), path)


def play(program, frame, receiver, store, *, frozen=False, revoke=False):
    if not check({"op": "verify", "frame": frame})["accepted"]:
        raise ValueError("invalid archived clock frame")
    source = frame["case"]
    prefix = frame["path"][:frame["cut"]]
    ticket = move(receiver, frame["input"], prefix)
    gap = update_gap(source, receiver, 0, prefix) if source != receiver else None
    opening_gap = gap

    # The public continuation owns its lexical replies. The adapter reads
    # only the next issued segment, the current receiver ticket and its gap.
    with store.transaction():
        store.dispatch({"op": "growth-cut", "version": 0, "facts": [SIGN_FACT, PAYLOAD_FACT]})
    vat = store.kernel
    cursor = program.cursor(vat, {})
    journal, callbacks = [], []
    public = {"journal": journal}
    while isinstance(cursor, OperationCursor):
        op = cursor.call.operation
        path = [-payload - 1 if negative else payload for negative, payload in cursor.call.argument]
        ticket = move(receiver, ticket, path)
        restored = ticket
        if gap is not None:
            if not frozen:
                gap = update_gap(source, receiver, gap, path)
            restored = move("old", ticket, [gap])

        # Under 'let', variable 1 is the tag and variable 2 the payload.
        # Both warrants held at the first request. At the second request
        # the receiving cut can have retired the payload warrant.
        if op == "sign":
            body = {"let": [{"known": SIGN_FACT}, {"var": 1}]}
        elif op == "payload":
            body = {"let": [{"known": PAYLOAD_FACT}, {"var": 2}]}
            with store.transaction():
                store.dispatch({"op": "growth-cut", "version": 1, "facts": [] if revoke else [PAYLOAD_FACT]})
        else:
            raise ValueError(f"unknown clock observer {op!r}")
        with store.transaction(read=True):
            cut = store.dispatch({"op": "growth-cut"})
            answer = _observe(vat, callbacks, op, body, restored, cut["facts"])
        journal.append({"operation": op, "path": path, "cut": cut["version"], "reply": answer})
        if not answer["accepted"]:
            public["status"] = "refused"
            break
        cursor = cursor.resume(vat, answer["value"])
    else:
        public.update(status="returned", value=list(cursor.value))
    return {"public": public, "opening_gap": opening_gap, "gap": gap,
            "receiver_ticket": ticket, "callbacks": callbacks}


def run():
    # The cut is before 9. Opening this prefix lets the client issue its own next segment.
    frame = result("suspend", "frame", case="old", input=0, path=[2, -1, 9], cut=2)
    program = client()

    def at(receiver, **options):
        with closing(Store(":memory:", 7 if receiver == "old" else 8, NativeKernel())) as store:
            return play(program, frame, receiver, store, **options)

    original = at("old")
    growing = at("grown")
    stale = at("grown", frozen=True)
    revoked_source = at("old", revoke=True)
    revoked_receiver = at("grown", revoke=True)

    # Compare the complete certified observer input and output at each
    # public request, including the evidence, for both receiving cuts.
    for direct, carried in ((original, growing), (revoked_source, revoked_receiver)):
        assert direct["public"] == carried["public"]
        assert direct["callbacks"] == carried["callbacks"]
        assert all(call["request"][0] == 20 for call in carried["callbacks"])
    assert original["public"]["value"] == [1, 4]
    assert original["public"]["journal"][1]["path"] == [7, -1]
    assert (growing["opening_gap"], growing["gap"], growing["receiver_ticket"]) == (2, 8, -4)
    assert stale["public"]["value"] == [0, 6]
    assert stale["public"]["journal"][1]["path"] == [-2, 0]
    assert revoked_receiver["public"] == {
        "journal": [growing["public"]["journal"][0],
                    {"operation": "payload", "path": [7, -1], "cut": 2, "reply": {"accepted": False}}],
        "status": "refused",
    }
    return {"frame": frame, "source": original["public"], "carried": growing["public"],
            "streaming_receipt": {"at_open": growing["opening_gap"], "at_return": growing["gap"],
                                  "receiving_ticket_at_return": growing["receiver_ticket"]},
            "frozen_opening_receipt": stale["public"], "warrant_revoked": revoked_receiver["public"]}


if __name__ == "__main__":
    print(json_words.dumps(run(), indent=2))
