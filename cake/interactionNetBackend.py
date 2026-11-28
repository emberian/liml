"""A persistent CakeML admission checker for InteractionNet(admission=...)."""
from __future__ import annotations

import os
import subprocess
import threading
from .replay import native_worker


class CheckedRouting:
    """Own one native worker; use as a context manager or call close()."""

    def __init__(self, executable=None):
        command = (executable or os.environ.get("INTERACTION_NET_WORKER")
                   or native_worker("interactionNetWorker"))
        self._lock = threading.Lock()
        self._process = subprocess.Popen([command], stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, text=True)
        try:
            if self._exchange([0]) != [17, 1]:
                raise RuntimeError("incompatible interaction-net worker protocol")
        except BaseException:
            self.close()
            raise

    def _exchange(self, words):
        with self._lock:
            process = self._process
            if process is None:
                raise RuntimeError("interaction-net worker is closed")
            process.stdin.write(" ".join(map(str, words)) + "\n")
            process.stdin.flush()
            answer = process.stdout.readline()
            if not answer:
                raise RuntimeError("interaction-net worker exited before replying")
            return [int(word) for word in answer.split()]

    def __call__(self, bound, incoming, permitted, prior_cursor, cursor, reacts):
        # Only equality of endpoint names matters. Per-call interning keeps the
        # two routes' complete identifiers intact under an injective renaming.
        symbols = {}

        def symbol(value):
            return symbols.setdefault(value, len(symbols))

        def fields(route):
            return [symbol(route.provider), symbol(route.sink), symbol(route.slot),
                    route.epoch, symbol(route.origin)]

        old = [0] * 5 if bound is None else fields(bound)
        words = [1, int(bound is not None), *old, *fields(incoming),
                 int(permitted), 0 if prior_cursor is None else prior_cursor + 1,
                 cursor, int(reacts)]
        response = self._exchange(words)
        if len(response) != 1 or response[0] not in (0, 1, 2):
            raise RuntimeError("invalid decision from interaction-net worker")
        return response[0]

    def close(self):
        with self._lock:
            process = self._process
            self._process = None
            if process is not None:
                try:
                    process.stdin.close()
                finally:
                    process.stdout.close()
                    process.wait()

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        self.close()
