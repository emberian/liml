"""A versioned line protocol for persistent CakeML word-list workers."""
from __future__ import annotations

import os
import subprocess
import threading

from runtime.language import decimal_integer, decimal_text
from .replay import native_worker


class WordWorker:
    def __init__(self, program, setting, handshake, executable=None, *, megabytes=None, settings=None):
        command = executable or os.environ.get(setting) or native_worker(program)
        self._program = program
        self._lock = threading.Lock()
        environment = None
        if megabytes is not None:
            # The CakeML runtime reserves its heap and stack at start, 1 GB each by default.
            environment = dict(os.environ, CML_HEAP_SIZE=str(megabytes), CML_STACK_SIZE=str(megabytes))
        if settings:
            environment = dict(os.environ if environment is None else environment, **settings)
        self._process = subprocess.Popen([command], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         text=True, env=environment)
        try:
            if self.exchange([0]) != handshake:
                raise RuntimeError(f"incompatible {program} protocol")
        except BaseException:
            self.close()
            raise

    @staticmethod
    def _line(words):
        return " ".join(map(decimal_text, words)) + "\n"

    def exchange(self, words):
        words = tuple(words)
        if any(type(x) is not int or x < 0 for x in words):
            raise ValueError("the worker accepts only natural-number words")
        with self._lock:
            process = self._process
            if process is None:
                raise RuntimeError(f"{self._program} is closed")
            process.stdin.write(self._line(words))
            process.stdin.flush()
            answer = process.stdout.readline()
            if not answer:
                raise RuntimeError(f"{self._program} exited before replying")
            return [decimal_integer(word) for word in answer.split()]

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
