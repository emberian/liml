# Kill and resume of an image that compiles new code while it runs

The image is the bootstrapped CakeML compiler started as `cake --repl`: each declaration typed at the prompt is
parsed, type-checked and compiled by the compiler inside the image, and the machine code is installed with
CakeML's `Eval` primitive. In CakeML a program that uses `Eval` has to contain the compiler, so this is the one
Eval program upstream ships. Its contact with the world is the basis FFI.

- `basis_ffi.c`: upstream's file, unchanged (the release's copy and the copy at the pinned commit `ed31510b` are
  byte-equal, SHA-256 `04da4d58…`). CakeML's licence applies to it.
- `replay_ffi.c`, `basis_rename.h`: the record/replay layer between the image and `basis_ffi.c` (about 150 lines
  of C under a long header, trusted). Its header lists every FFI entry point and what replay does with it.
- `build.sh`: links `cake.S`, `basis_ffi.c` and `replay_ffi.c`. `run-until-killed.sh`: runs a session and kills
  the image by its recorded PID. `demo.sh`: the experiment below.

No interpreter or script carries semantics: outside CakeML the run depends on the C files, the C compiler and
linker, and the OS. The shell scripts move files, feed input and compare output.

## What the layer does

Each FFI call `ffiNAME(c, clen, a, alen)` may change only `a`; the reply is the content of `a` on return.

- **Record**: perform the call, append `(call, hash of the question, alen, a)` to the journal with one `write`,
  then `fdatasync` (the data and the file size; timestamps are not needed), then return to the image.
- **Replay** (journal not exhausted): perform nothing. Check that the next record is for this call, with this
  `alen` and the same question (the call name and the bytes of `c` and `a` at the call); if not, stop with exit
  code 5. Copy the recorded bytes into `a`. When the journal ends, continue in record mode on the same file.
- A record cut short by a crash is removed when it is met (exercised by hand: journal truncated by 5 bytes, the
  resumed output is unchanged).
- **Outputs**: by default a replayed `write` is not performed. The record order is "perform, then journal", so a
  journaled write was performed by the recorded process, and the outputs of the dead and the resumed process
  concatenate to the uninterrupted output. A write performed in the instant before the kill and not yet
  journaled is performed again after resume, so delivery is at least once in that window. With
  `REPLAY_OUTPUT=repeat` the resumed process writes the replayed output to descriptors 1 and 2 again.
- **Inputs**: an input consumed by a call that was not yet journaled when the process died is lost.
- **Descriptors** opened before the cut and still open do not exist in the resumed process. Calls on them are
  answered with the failure reply and are not performed (exercised by hand: a file opened before the kill; after
  resume its `closeIn` raises, and a new `openIn` gets a different descriptor). The files the dead process
  wrote are not recreated.
- The empty-name FFI is not journaled: without `DEBUG_FFI` it does nothing, and in the semantics it has no event.

At start-up the REPL reads `config_enc_str.txt` (7 MB, the compiler's own configuration) and `repl_boot.cml`
through the FFI. Those reads are replies, so they are in the journal, and the resuming machine needs neither file.

## Run of 2026-11-28

Machine A and machine B are two x86-64 Linux machines in different places, with different kernels and C
libraries. Both link the same `cake.S` (CakeML release v3400, SHA-256 `c65d0b9f…`; see "Which bytes").
The session defines a counter, a function that changes it, and a list of closures built from run-time values,
all of which live only in A's heap. A is killed with SIGKILL after it has read the first six characters of the
next declaration (`fun tw`). The 7 MB journal is the only thing copied to B, where the image starts in an empty
directory, replays 2103 replies, and reads the rest of the declaration (`ice x = …`) from its own standard
input. Output of `demo.sh`, unedited:

```

== build on A and on B (same cake.S, same C files)
built ./cake from cake.S c65d0b9fc01af5e1…
Linux 6.11.0-29-generic x86_64
c65d0b9fc01af5e119dd01329e91230aadbc0994af5b312624f10078a2869820  -
built ./cake from cake.S c65d0b9fc01af5e1…
Linux 6.12.107+deb13-cloud-amd64 x86_64
c65d0b9fc01af5e119dd01329e91230aadbc0994af5b312624f10078a2869820  -

== control: one uninterrupted session on A (start-up output cut: last 15 lines)
> val counter = <ref>: int ref
> val bump = <fun>: int -> int
> val hist = <ref>: (int -> int) list ref
> val learn = <fun>: int -> int
> val it = 5: int
> val it = 2: int
> val it = 12: int
> val it = 3: int
> val twice = <fun>: int -> int
> val apply_all = <fun>: int -> int list
> val it = [22; 15; 1]: int list
> val it = 324: int
> val it = [232; 218; 2]: int list
> val it = 212: int
> 

== A: start, type the first declarations and the beginning of the next, then kill -9
image (pid 1062682) killed with SIGKILL; journal 7149523 bytes
> val counter = <ref>: int ref
> val bump = <fun>: int -> int
> val hist = <ref>: (int -> int) list ref
> val learn = <fun>: int -> int
> val it = 5: int
> val it = 2: int
> val it = 12: int
> val it = 3: int
> 

== move: the journal, and nothing else, goes from A to B
a.journal
7149523
d7d5e4090384ea648f255dff952e6865887a76176bbc55264f079b04dc39e20d  -

== B: start the image on the journal, then type the rest
val twice = <fun>: int -> int
> val apply_all = <fun>: int -> int list
> val it = [22; 15; 1]: int list
> val it = 324: int
> val it = [232; 218; 2]: int list
> val it = 212: int
> 

== check: A's output followed by B's output is the control's output
A ++ B equals control (2266 bytes)

== B again with REPLAY_OUTPUT=repeat: replayed writes are performed again
B alone equals control

== tooth 1: one byte of a recorded reply changed in the middle (bump 5 becomes bump 4)
replay_ffi: journal has write/2052, program asks write/2052 with different bytes
replay_ffi: replay mismatch (record 2048)
exit code 5
tooth 1 ok: the replay stops

== tooth 2: one byte of the last input changed (fun tw becomes fun tv)
val tvice = <fun>: int -> int
> val apply_all = <fun>: int -> int list
> val it = [22; 15; 1]: int list
> ERROR: Undefined variable: twice at line 2

twice 100;
^^^^^^
> val it = [32; 18; 2]: int list
> val it = 12: int
> 
tooth 2 ok: the corrupted journal gives a different continuation
```

What this shows and what it does not:

- `twice`, defined half on A and half on B, calls `bump`, compiled on A by the image's own compiler and
  installed with Eval there; B rebuilt that code by running the compiler again on the replayed input.
  `apply_all 1 = [22; 15; 1]` uses the two closures captured on A and the counter value 12 left by A.
- A's output followed by B's output is byte-equal to the uninterrupted control (2266 bytes). With
  `REPLAY_OUTPUT=repeat`, B alone prints the whole control output: the 35 lines of the start-up banner and
  the eight answers A had already given are printed a second time, by design of that mode.
- Tooth 1: one byte of a recorded reply changed. The image then computes a different answer, asks to write
  different bytes than the journal has at that point, and the layer stops it. Tooth 2: a byte of the last
  recorded input changed, after which nothing in the journal constrains the image: it runs on and its
  continuation differs from the control.
- The kill is in the middle of an input, while the image is blocked in `read`. A kill between a write and its
  journal record (the at-least-once window) was not staged.
- The journal was byte-identical in two runs of the demo (SHA-256 `d7d5e409…`).
- Replay cost is the whole history: B recompiles everything A compiled. Here that takes B half a second.

## Which bytes

The run above uses the `cake.S` of the CakeML v3400 release (40 MB, SHA-256
`c65d0b9fc01af5e119dd01329e91230aadbc0994af5b312624f10078a2869820`, from upstream's `cake-x64-64.tar.gz`). It is
not checked in. The release is a different compiler commit from our pin `ed31510b`. **No theorem in this tree
names those bytes.** Upstream's build of that release produced a theorem about them; we did not build it.

The same program at the pin, compiled in the logic, is upstream's own bootstrap: `compiler/bootstrap/translation`
(the compiler translated to CakeML abstract syntax, `compiler64_prog`) and then
`compiler/bootstrap/compilation/x64/64/x64BootstrapScript.sml`, which evaluates `compile` on that program inside
HOL, writes `cake.S`, and proves `compiler64_compiled`. State of that build: **not finished. Started 2026-11-28 19:43 UTC on the build box and
terminated at 20:03 UTC by the box's low-memory guard** (the machine as a whole ran short of memory; this build's
peak was 12.7G of its 48G cap), with 101 theories built and 61 to go, none of the translation chain among them.
It was not restarted; it resumes from where it stopped when the box has room. It runs in a private copy of the toolchain's CakeML tree
(target `x64BootstrapTheory`, `Holmake -j 4`, 48G cap). Two things differ from a plain checkout of the pin, both
build plumbing: the INCLUDES lines of four Holmakefiles (`compiler/bootstrap/translation`, `compiler/encoders/arm7`,
`mips`, `riscv`) point at a private copy of HOL's `examples/l3-machine-code` instead of the shared HOL tree, so
that the ARM, MIPS and RISC-V machine models are built outside the shared toolchain; no theory script is changed.
Skipped: the 32-bit and s-expression bootstraps, the release tarball and its tests, and the `proofs`
subdirectory (`replProof`, `x64BootstrapProof`: the REPL's never-fails theorem and the end-to-end statement).
Until it finishes, nothing here was run on bytes that a theorem we built names.

## Which theorem covers this run

Short answer: today none. The statement that would cover it is not proved, here or upstream. In detail, against
the statements as they stand:

**The theorem.** `resumeReplayTheory.resume_by_replay_gen` (`deep/hol/t1`, built, no `cheat`): for any tree `src`,

    prune (inr P) F src (machine_sem_itree cfgA0) ∧ prune (inr P) F src (machine_sem_itree cfgB0) ∧
    EVERY P rs ∧ replay cfgA0 rs = SOME cfgA
    ⇒ ∃img. follow src (MAP INR rs) = SOME img ∧ prune (inr P) F img (machine_sem_itree cfgA) ∧
            ((∃cfgB. replay cfgB0 rs = SOME cfgB ∧ prune (inr P) F img (machine_sem_itree cfgB) ∧
                     asked (machine_sem_itree cfgB0) (MAP INR rs) = asked (machine_sem_itree cfgA0) (MAP INR rs))
             ∨ B runs out of memory during the replay)

For this run `rs` is the list of the 2103 recorded replies, `cfgA0` and `cfgB0` are the two machines at start,
and `src` has to be the source-level tree of the REPL program started with the compiler as its Eval state.

| hypothesis | status for this run |
|---|---|
| `prune (inr P) F src (machine_sem_itree cfgA0)`, and the same for B | **Not proved anywhere.** Upstream's `backend_itreeProofTheory.itree_compile_correct` gives it only for `src = itree_semantics prog`, the small-step tree, which has no Eval case; its proof needs `eval_state = NONE`. The REPL runs with `eval_state = SOME …`. The planned theorem (`itree_compile_correct_eval`, then `resume_by_replay_eval`) is not in the tree: `deep/hol/evalc/evalItree` at the time of writing contains the agreement lemma `itree_of_sem_agrees` (the new tree `itree_of_sem` equals upstream's when there is no Eval) and `ffi_invariant_itree_of_sem`, and announces `tree_spec_IMP_prune` and `itree_compile_correct_eval`, which will take the three-clause characterisation of `itree_of_sem` (`itree_of_sem_spec`, in progress in `deep/hol/eval/oracleSpec`) as a hypothesis. I did not build either directory. |
| `EVERY P rs` | Depends on the `P` the missing theorem is stated for: the set of replies along which the source tree is safe. See "never fails" below. |
| `replay cfgA0 rs = SOME cfgA` | **Assumed.** It says the modelled machine A, given these replies, reaches a further FFI call each time. That the physical process is that machine and that the journal holds exactly the replies it received rests on the C layer and `installed` below. |

When `itree_compile_correct_eval` exists it will inherit the hypotheses of upstream's
`backendProofTheory.compile_correct_eval` (built in the shared toolchain), instantiated at the REPL as upstream does
in `compiler/bootstrap/compilation/x64/64/proofs/x64BootstrapProofScript.sml` (`compile_correct_applied`). For this
program they stand as follows.

| hypothesis | status |
|---|---|
| `compile x64_config init_conf compiler64_prog = SOME (code, data, info)` | Upstream theorem `x64BootstrapTheory.compiler64_compiled`, by evaluation in the logic. For the release bytes that ran: not built by us, and for a different commit. For the pin: the build above, stopped unfinished. |
| `backend_config_ok x64_config init_conf` | Upstream `backend_config_ok_init_conf` (`x64BootstrapProofScript.sml`). Not built by us (the `proofs` directory was skipped). |
| `opt_eval_config_wf x64_config info (SOME compiler_instance)` | Upstream, discharged inside `compile_correct_applied2` from `compiler_instance_lemma` (same file). Not built by us. |
| `mc_conf_ok mc`, `mc_init_ok x64_config x64_backend_config mc` | **Assumed**: the processor is the modelled x86-64. |
| `installed code cbspace data data_sp … mc … ms` | **Assumed**: assembler, linker, loader and the start-up code in `basis_ffi.c` put the bytes in memory in a state meeting CakeML's entry conditions, on each machine. |
| the program never fails (`Fail ∉ semantics_prog …`, or its tree form `safe_itree`) | Upstream `repl_not_fail_thm` (`x64BootstrapProofScript.sml`, from `replProofTheory`): `has_repl_flag (TL cl) ∧ STD_streams fs ∧ wfFS fs ∧ wfcl cl ∧ hasFreeFD fs ∧ file_content fs «config_enc_str.txt» = SOME conf ⇒ Fail ∉ semantics_prog (init_eval_state_for cl fs) init_env compiler64_prog`. Not built by us. **It does not reach this run**, for two reasons. (1) It is about one oracle, the file-system model `basis_ffi cl fs`, not about a list of replies; the tree theorem needs safety along the replies actually delivered, and no statement connects the two. (2) In that model the FFI name `poll_sigint` has no case (`basis_ffiTheory.basis_ffi_oracle_def` ends in `Oracle_final FFI_failed`), and the REPL's input loop (`repl_boot.cml`, `Interrupt.check`) calls it before reading every token. In this run it is reply number 1753, straight after the first prompt and before the first typed character is read. So in upstream's model the REPL's run ends there with a failed FFI call, and the theorem is silent about everything typed afterwards. This is from reading the definitions; I did not prove it. |
| the FFI behaves as the oracle | **Assumed**: `replay_ffi.c`, `basis_ffi.c`, the C library and the OS change only the array `a`, keep its length, and in replay return exactly the recorded bytes. The question check and the two teeth test this on one run; they prove nothing. |
| out of memory | The conclusion allows B to stop with `OutOfMemory` during the replay, and either machine at any time. Nothing bounds it. Both machines ran with the default 1 GB heap and did not run out. |

What the run adds to the missing theorem is an observation of its conclusion on one input: B got through `rs`,
asked the same 2103 questions as A (by hash), and its behaviour afterwards on six further declarations was that
of the uninterrupted machine.
