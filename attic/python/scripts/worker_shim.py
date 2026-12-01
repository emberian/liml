#!/usr/bin/env python3
"""Stand between the Python host and one native worker.

Started by cake/replay.py when LIML_WORKER_SHIM is set. Forwards every request
to the real worker and copies its reply, with two additions:

  LIML_SHIM_LOG=<file>     append "program<TAB>key<TAB>refused" for each call
  LIML_SHIM_ACCEPT=<key>   replace every refusal of that check by the reply "1"
                           (<key> is "all", a program name, or "vat-worker:<opcode>")

A reply counts as a refusal when it is empty or its first word is 0, and for
the vat worker also when it is the malformed-input reply 2.
"""
import os
import subprocess
import sys

ONE_SHOT = {"vat-worker", "function-worker"}  # cake/harness.cml reads all of stdin


def key_of(program, words):
    return f"{program}:{words[0]}" if program == "vat-worker" and words else program


def refused(program, reply):
    words = reply.split()
    return not words or words[0] == "0" or (program == "vat-worker" and words == ["2"])


def answer(program, request, reply):
    key = key_of(program, request.split())
    no = refused(program, reply)
    log = os.environ.get("LIML_SHIM_LOG")
    if log:
        with open(log, "a") as out:
            out.write(f"{program}\t{key}\t{int(no)}\n")
    target = os.environ.get("LIML_SHIM_ACCEPT", "")
    if no and target in ("all", program, key):
        return "1\n"
    return reply


def main():
    program, binary = sys.argv[1], sys.argv[2]
    if program in ONE_SHOT:
        request = sys.stdin.read()
        done = subprocess.run([binary], input=request, text=True, stdout=subprocess.PIPE)
        if done.returncode:
            return done.returncode
        sys.stdout.write(answer(program, request, done.stdout))
        return 0
    worker = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    first = True
    for request in sys.stdin:
        worker.stdin.write(request)
        worker.stdin.flush()
        reply = worker.stdout.readline()
        if not reply:
            break
        # The first exchange of a session is the protocol handshake.
        sys.stdout.write(reply if first else answer(program, request, reply))
        sys.stdout.flush()
        first = False
    worker.stdin.close()
    return worker.wait()


if __name__ == "__main__":
    sys.exit(main())
