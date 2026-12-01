"""A store's connection to the worker that decides its grants, guarded writes and custody.

Transport only. It numbers names, sends one request and returns the reply, and
keeps the worker's own dump beside the journal so a reopened store continues
from the state the worker last reported. It never reads a number out of that
dump and never compares an epoch, a version or a holder.
"""
from cake.liveStateBackend import LiveState
from . import json_words
from .language import decimal_integer, decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS worker_names (number INTEGER PRIMARY KEY AUTOINCREMENT, label TEXT NOT NULL UNIQUE);
CREATE TABLE IF NOT EXISTS worker_image (
  singleton INTEGER PRIMARY KEY CHECK(singleton = 1), revision INTEGER NOT NULL, words TEXT NOT NULL
);
"""


class LiveCustodian:
    def __init__(self, db):
        self._db = db
        self._worker = None
        self._revision = None
        self._saved = None

    def close(self):
        worker, self._worker = self._worker, None
        if worker is not None:
            worker.close()

    def forget(self):
        """After a rollback the process may hold requests the journal does not. Drop it."""
        self.close()

    def _current(self):
        row = self._db.execute("SELECT revision FROM worker_image WHERE singleton=1").fetchone()
        revision = 0 if row is None else row[0]
        if self._worker is None or revision != self._revision:
            # Another connection saved a later image, or this is the first request.
            self.close()
            text = ""
            worker = LiveState()
            try:
                if row is not None:
                    text = self._db.execute("SELECT words FROM worker_image WHERE singleton=1").fetchone()[0]
                    if worker.load([decimal_integer(word) for word in text.split()]) != 0:
                        raise RuntimeError("the worker refused part of its own saved state")
            except BaseException:
                worker.close()
                raise
            self._worker, self._revision, self._saved = worker, revision, text
        return self._worker

    def name(self, *label):
        """The number of this label. A label keeps its number and a number is never given twice."""
        text = json_words.dumps(list(label))
        found = self._db.execute("SELECT number FROM worker_names WHERE label=?", (text,)).fetchone()
        if found is None:
            return self._db.execute("INSERT INTO worker_names(label) VALUES (?)", (text,)).lastrowid
        return found[0]

    def read(self, request, *words):
        """Send a request that changes nothing: law_read, object_read or owner_read."""
        return getattr(self._current(), request)(*words)

    def change(self, request, *words):
        """Send law, regraft, claim, delegate or advance, and save what the worker then holds.

        The image is written in the caller's SQLite transaction, with the event that records the reply.
        """
        worker = self._current()
        reply = getattr(worker, request)(*words)
        text = " ".join(map(decimal_text, worker.dump()))
        if text != self._saved:
            self._db.execute("INSERT OR REPLACE INTO worker_image VALUES (1,?,?)", (self._revision + 1, text))
            self._revision, self._saved = self._revision + 1, text
        return reply
