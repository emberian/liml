# Kill and resume: what was run

The program is `vat_prog` in `deep/hol/vat/vatProgScript.sml`: the journaling input shim and an event loop
whose state is a closure. Its only contact with the world is four FFI calls, implemented in `vat_ffi.c`
(about 100 lines of C, trusted). Nothing else is outside CakeML.

- `vat.x64.S`, `vat.arm8.S`: compiler output for the two targets (see "Where the bytes come from").
- `build.sh`: links `vat` for the machine it runs on.
- `run-until-killed.sh`: starts the vat, feeds inputs, waits for the answers, then `kill -9` by the recorded PID.
- `demo.sh`: the whole experiment below. Run it from the Mac: `VAT_SCRATCH=<dir> deep/vat/demo.sh`.

Inputs are lines: `+n` extends the pipeline with "add n", `^n` with "xor n", `@` composes the pipeline with
itself. After each input the vat emits the turn number and the pipeline applied to 0, 1, 2, 3.

## Run of 2026-11-28

A is hbox (x86-64 Linux). It answers four inputs and is killed with SIGKILL while blocked in `recv`. The
256-byte journal is the only thing copied off it. B1 is bb2 (x86-64 Linux, a different machine in a different
building); B2 is the Mac (arm64 macOS, a different instruction set, binary from `vat.arm8.S`). Each starts its
own binary on the journal and then receives three more inputs. Output of `demo.sh`, unedited except that the
scratch path is shortened to `$S`:

```

== build on hbox, bb2 and here
built ./vat (x64)
Linux 6.11.0-29-generic x86_64
built ./vat (x64)
Linux 6.12.107+deb13-cloud-amd64 x86_64
built $S/vat (arm8)
Darwin 27.2.0 arm64

== control: one uninterrupted run on hbox
turn 0: 05 06 07 08
turn 1: 06 05 04 0b
turn 2: 08 09 0a 13
turn 3: 09 0a 0b 14
turn 4: 12 13 14 1d
turn 5: 14 15 12 1b
turn 6: 1b 1c 19 22

== A: run on hbox, answer the first inputs, then kill -9
vat (pid 1959050) killed with SIGKILL after 4 turns
turn 0: 05 06 07 08
turn 1: 06 05 04 0b
turn 2: 08 09 0a 13
turn 3: 09 0a 0b 14
-rw-r--r-- 1 hbox hbox 256 Nov 28 10:40 a.journal

== move: copy the journal, and nothing else, off hbox
0c96349d8e0e87bbce67a93a64251d860dbd4891437e857e1e5c31cce0f515e4  $S/a.journal

== B1: resume on bb2 from the journal, then the remaining inputs
turn 0: 05 06 07 08
turn 1: 06 05 04 0b
turn 2: 08 09 0a 13
turn 3: 09 0a 0b 14
turn 4: 12 13 14 1d
turn 5: 14 15 12 1b
turn 6: 1b 1c 19 22

== B2: resume here (arm64) from the journal, then the remaining inputs
turn 0: 05 06 07 08
turn 1: 06 05 04 0b
turn 2: 08 09 0a 13
turn 3: 09 0a 0b 14
turn 4: 12 13 14 1d
turn 5: 14 15 12 1b
turn 6: 1b 1c 19 22

== check: A's output is a prefix of the control; each resumed run equals the control
A prefix ok (       4 turns)
B1 (bb2) equals control
B2 (here) equals control

== tooth: flip one byte of the journal (argument of the second record)
turn 0: 05 06 07 08
turn 1: 07 04 05 0a
turn 2: 0e 0b 08 0d
turn 3: 0f 0c 09 0e
turn 4: 18 15 12 17
turn 5: 1e 13 14 11
turn 6: 25 1a 1b 18
tooth ok: the corrupted journal gives a different continuation
```

What this shows and what it does not:

- Both resumed runs print the same seven lines as the uninterrupted control, on a second x86-64 machine and
  on arm64. Turns 4 to 6 depend on the closure built in turns 0 to 3, which exists only in A's heap; B rebuilt
  it by running the same code on the journal.
- **Outputs are at least once.** B prints turns 0 to 3 again. The program does not suppress `emit` during
  replay, on purpose: A may die after `jput` and before `emit`, so the resuming machine must emit. The
  re-emitted bytes are equal to A's, and they start with the turn number (bytes 0 and 1), so a sink can
  discard repeats. Exactly-once delivery to a sink that does not deduplicate is not provided.
- An input that A received but had not yet journaled when it died is lost with A. `recv` then `jput` is not
  atomic.
- Tooth: with one bit of the second journal record changed, the resumed run differs from the control from
  turn 1 onward.
- The kill happens while the vat waits for input. A kill in the middle of a turn is covered by the same
  mechanism (the journal already holds that turn's input) but was not exercised here.
