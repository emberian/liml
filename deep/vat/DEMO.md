# Kill and resume: what was run

The program is `vat_prog` in `deep/hol/vat/vatProgScript.sml`: the journaling input shim and an event loop
whose state is a closure. Its only contact with the world is four FFI calls, implemented in `machine/` (Rust; in `vat_ffi.c` when this was recorded)
(about 100 lines of C, trusted). Nothing else is outside CakeML.

- `vat.x64.S`, `vat.arm8.S`: the verified compiler's output for the two targets, produced inside HOL (see
  "Where the bytes come from").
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
vat (pid 3998657) killed with SIGKILL after 4 turns
turn 0: 05 06 07 08
turn 1: 06 05 04 0b
turn 2: 08 09 0a 13
turn 3: 09 0a 0b 14
-rw-r--r-- 1 hbox hbox 256 Nov 28 13:28 a.journal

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

## Where the bytes come from

`vat.x64.S` and `vat.arm8.S` are written by the HOL build of `deep/hol/compile/vatCompileX64Script.sml` and
`vatCompileArm8Script.sml`: the CakeML compiler is evaluated inside the logic on the term `vat_prog`
(upstream `eval_cake_compile_x64` / `eval_cake_compile_arm8`, pinned CakeML `ed31510b`), and the same
evaluation that yields the theorem prints the assembly file. The checked-in files have the SHA-256 of the
files that build wrote on hbox (`ebdbcec4…` x64, `f9ea2917…` arm8). No s-expression, parser or `cake`
binary is involved, so the running machine code is the code the theorem names.

An earlier build went through the v3400 release `cake` binary on a hand transcription of the program. It
behaved the same in this demo, but its assembly is **not** byte-equal to the in-logic output (the release is
a different compiler commit from the pinned source), so it was dropped. Compared: the two `.S` files with
`cmp`, both targets.

## What is proved about these bytes, and what is assumed

Theorems (hbox, HOL4 `a9846ebe`, CakeML `ed31510b`, no `cheat`):

- `vatTypeTheory.vat_prog_infertype`, `vat_prog_infers`: `infertype_prog init_config vat_prog = M_success …`.
- `vatCompileX64Theory.vat_x64_compiled_thm`:
  `compile x64_config (set_oracle x64_backend_config vat_x64_oracle) vat_prog = SOME (vat_x64_code, vat_x64_data, vat_x64_info)`,
  with 68282 code bytes, 397 data words, no shared-memory entries, and `prog_syntax_ok vat_prog`.
  `vatCompileArm8Theory.vat_arm8_compiled_thm` likewise.
- `vat_x64_loadable`, `vat_arm8_loadable`: for any `mc` with `is_x64_machine_config mc`
  (resp. `is_arm8_machine_config mc`), the first four conjuncts of `loaded vat_prog mc ms`
  (`resumeReplayTheory.loaded_def`): the `compile` equation, `backend_config_ok`, `mc_conf_ok`, `mc_init_ok`.

Still assumed, as in upstream's own x64 examples:

- `installed vat_x64_code cbspace vat_x64_data data_sp … mc … ms`: the assembler, linker and OS loader put
  these bytes in memory and start the machine in a state satisfying CakeML's entry conditions, and
  `is_x64_machine_config mc`: the hardware is the modelled ISA.
- The `vat` link of `machine/` (then `vat_ffi.c`) behaves as the FFI oracle the theorems quantify over: it changes only the array it is given,
  keeps its length, and (for the journal) has the single-cursor behaviour described at the top of the file.
- (No longer assumed.) `safe_itree P (itree_semantics vat_prog)` for every `P` is `vat_prog_safe`
  (`hol/safe/vatSafe`), derived from the inferencer's success above through inference soundness, type
  soundness and upstream's `itree_semantics`. The relation between the live replies and the journal replies
  is derived too (`hol/safe/vatReplay`), and `vat_x64_arm8_resume` (`hol/safe/vatResumeX64Arm8`) states
  resume by replay for these two binaries with only the first bullet as hypotheses, plus
  `replay (mcA,msA) ra = SOME cfgA`.
- Out of memory: the theorem lets either machine stop with `OutOfMemory` at any point.
