"""Client of the long-lived worker that owns slot bindings, grants, guarded targets and custody.

One method per request of `ws_step` in hol/liveStateScript.sml. Every method
encodes its arguments as naturals, sends one line and decodes the one reply.
Nothing is remembered here between calls.

The worker is a vat (deep/hol/wstate). Given a journal path it records every
request before answering it, and a worker started later on the same file
rebuilds its state by replaying it. Without one the state lives in the process.
"""
import os

from runtime.language import decimal_text
from .word_worker import WordWorker


class LiveState(WordWorker):
    """Own one native worker; use as a context manager or call close()."""

    def __init__(self, executable=None, *, journal=None):
        # An inherited WS_JOURNAL would make every worker of this process share one file.
        settings = {"WS_JOURNAL": "" if journal is None else os.fspath(journal)}
        super().__init__("liveStateWorker", "LIVE_STATE_WORKER", [41, 1], executable, megabytes=64,
                         settings=settings)

    def process_id(self):
        return self._process.pid

    @staticmethod
    def _line(words):
        # Every word is followed by one space. This is the form the worker's own
        # printer produces and its parser is proved to read back.
        return "".join(decimal_text(word) + " " for word in words) + "\n"

    def _ask(self, words, shape):
        reply = self.exchange(words)
        if not reply or reply[0] != 1 or not shape(reply[1:]):
            raise RuntimeError(f"liveStateWorker answered request {words[0]} with {reply}")
        return reply[1:]

    @staticmethod
    def _optional(value):
        return [0] if value is None else [1, *value]

    @staticmethod
    def _envelope(provider, sink, slot, epoch, birth, cursor, permitted, event, value):
        return [provider, sink, slot, epoch, birth, cursor, int(permitted), int(event),
                *LiveState._optional(value)]

    def bind(self, sink, slot, origin, provider):
        """Rebind one input slot to `provider`, or to nothing. Return its new epoch."""
        peer = [0, 0] if provider is None else [1, provider]
        return self._ask([1, sink, slot, origin, *peer], lambda r: len(r) == 1)[0]

    def mail(self, provider, sink, slot, epoch, birth, cursor, permitted, event, value):
        """Offer one envelope. 0: discarded. 1: cursor advanced. 2: payload stored, react."""
        words = self._envelope(provider, sink, slot, epoch, birth, cursor, permitted, event, value)
        return self._ask([2, *words], lambda r: len(r) == 1 and r[0] in (0, 1, 2))[0]

    def plan(self, provider, sink, slot, epoch, birth, cursor, permitted, event, value):
        """What mail would answer for this envelope now. Changes nothing."""
        words = self._envelope(provider, sink, slot, epoch, birth, cursor, permitted, event, value)
        return self._ask([12, *words], lambda r: len(r) == 1 and r[0] in (0, 1, 2))[0]

    def read(self, sink, slot):
        """Return (epoch, birth, provider or None, cursor or None, payload words or None)."""
        r = self._ask([3, sink, slot], lambda r: len(r) >= 6 and r[2] in (0, 1) and r[5] in (0, 1)
                      and (r[2] or not r[3]) and (r[5] or len(r) == 6))
        return (r[0], r[1], r[3] if r[2] else None, r[4] - 1 if r[4] else None,
                r[6:] if r[5] else None)

    def dump(self):
        """The worker's whole state as words: every cell, law, guarded target and custody head."""
        return self._ask([13], lambda r: True)

    def load(self, image):
        """Install a dump. Return how many of its items the worker refused (0 for a fresh worker)."""
        return self._ask([14, *image], lambda r: len(r) == 1)[0]

    def law(self, name, granted):
        """Grant or revoke one name. Return (law epoch, granted)."""
        r = self._ask([5, name, int(granted)], lambda r: len(r) == 2 and r[1] in (0, 1))
        return r[0], r[1] == 1

    def law_read(self, name):
        r = self._ask([6, name], lambda r: len(r) == 2 and r[1] in (0, 1))
        return r[0], r[1] == 1

    def regraft(self, grant, world, authority, key, epoch, expected, ready, replacement):
        """Guarded write under the captured token. Return (0, new version) or (refusal, version)."""
        words = [7, grant, world, authority, key, epoch, expected, int(ready), *replacement]
        return tuple(self._ask(words, lambda r: len(r) == 2))

    def object_read(self, key):
        """Return (version, words) of one guarded target."""
        r = self._ask([8, key], lambda r: len(r) >= 1)
        return r[0], r[1:]

    def claim(self, endpoint, owner, session):
        """Open custody of an unclaimed endpoint at epoch 0."""
        return self._ask([9, endpoint, owner, *session], lambda r: len(r) == 1 and r[0] in (0, 1))[0] == 1

    def _turn(self, words):
        r = self._ask(words, lambda r: r == [0] or len(r) == 2 and r[0] == 1)
        return r[1] if r[0] else None

    def delegate(self, endpoint, actor, expect, heir):
        """Hand the endpoint to `heir`. Return the new custody epoch, or None when refused."""
        return self._turn([10, endpoint, actor, expect, 0, heir])

    def advance(self, endpoint, actor, expect, session):
        """Replace the session. Return the new custody epoch, or None when refused."""
        return self._turn([10, endpoint, actor, expect, 1, *session])

    def owner_read(self, endpoint):
        """Return (owner, epoch, session), or None for an unclaimed endpoint."""
        r = self._ask([11, endpoint], lambda r: r == [0] or len(r) >= 3 and r[0] == 1)
        return (r[1], r[2], r[3:]) if r[0] else None
