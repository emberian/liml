# The state worker

One long-lived process per interaction graph. It keeps the slot board (binding epochs, cursors, values), the
grant law, guarded targets and custody heads, and answers one request line at a time. The Python client is
`cake/liveStateBackend.py`; what that Python is still trusted for is in `TRUST-PYTHON.md`.

## What is proved, in order

| Theory | Theorem | Says |
|---|---|---|
| `hol/liveStateScript.sml` | `ws_threading` | `ws_abs (ws_exec F st calls) = FOLDL hol_step (ws_abs st) calls`: any sequence of calls folds the steps of `interactionNet` (`irewire`, `ideliver`), `regraftGuard` (`set_policy`, `regraft_step`) and `endpointCustody` (`ec_step`). |
| same | `wire_replaced_route_never_reappears`, `wire_revoked_provider_stays_silent`, `wire_revoked_token_never_resurrects`, `wire_custody_epoch_spent` | The epoch and revocation theorems restated on reply words, after an arbitrary later call sequence. |
| same | `ws_resume_exact`, `wire_resume_replies` | Request 13 answers with the whole state as saved items and request 14 installs them. For every reachable state `st` (`ws_reachable_wf`): `ws_abs (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) = ws_abs st`, and that fresh worker's replies to any later calls (other than 13 itself) equal `ws_run F st calls`. |
| same | `wire_revocation_survives_resume`, `wire_revoked_token_dead_after_resume` | A provider revoked before the snapshot stays silent in the resumed worker until granted anew; a token captured before a revocation is refused after any calls, a snapshot, a resume and any calls after it. A fork is a second fresh worker loading the same answer. |
| same | `wire_ungranted_name_cannot_write` | A guarded write (request 7) under a name whose law was never edited is refused: writing needs a grant that was made. |
| `liveStateServeScript.sml` | `ws_parse_show`, `ws_lines_show`, `ws_outs_show` | The request format parses back to the packet, and a standard input made of request lines yields the reply lines of `ws_run`. |
| same | `serve_spec` | Characteristic-formula specification of the loop against CakeML's basis (`STDIO`, `INSTREAM_LINES`). |
| `liveStateProgScript.sml` | `main_whole_prog_spec`, `liveState_semantics` | `whole_prog_spec`: for every standard input, standard output is `concat (ws_outs F ws_init lines)`. |
| `liveStateX64CompileScript.sml`, `liveStateArm8CompileScript.sml` | `liveState_*_compiled` | The CakeML compiler evaluated inside HOL (`cv_compute`) on `liveState_prog`. It writes the `.S` file that ships. |
| `liveStateProofScript.sml`, `liveStateArm8ProofScript.sml` | `liveState_x64_replies`, `liveState_arm8_replies` | CakeML's `compile_correct` applied to that machine code: every machine behaviour is the specified run or a prefix of it ended by running out of memory. |

There is no hand-written adapter in this worker: the parser, printer and loop are in the program the theorems
are about. The ten older stateless workers still use `cake/harness.cml` and the release compiler binary.

`liveStateLax*` is a test-only twin with every check accepting, used by `tests/always_accept.py`. No theorem
mentions it beyond its own input/output specification.

## Trusted without proof

1. The HOL4 kernel, Poly/ML, and the definitions of CakeML's semantics, the x64/ARMv8 machine models and
   `basis_ffi` (the model of the file system that the theorems quantify over).
2. The hypotheses of the final theorem: `installed … ms` (the linker and loader put the code and data where
   the theorem assumes) and `is_x64_machine_config mc` / `is_arm8_machine_config mc`; `wfcl cl`, `wfFS fs`,
   `STD_streams fs`.
3. `basis_ffi.c` (the C implementation of `read`/`write`), the system assembler, C compiler and linker, the
   operating system and the hardware.
4. That the `.S` printed from the proved byte list is the file in `cake/generated/` (gzip, `scp`, git).
5. The file-system model treats standard input as a text that exists up front. The theorem fixes the output
   for every such text. It does not state that reply k is written before request k+1 is read, which the
   client relies on.
6. Out of memory: the machine may stop early. The client treats a dead worker as an error.
7. The state lives only in the process. Nothing is journalled. A snapshot is the answer to request 13 and is
   installed with request 14; the theorems cover an image that is returned unmodified to a worker that has done
   nothing. An edited image is not detected: whoever can write one chooses the state it installs.
8. Request 13 lists entries in the order they were first written, so its own reply is not a function of the
   abstract state; `wire_resume_replies` excludes it.

## Rebuild

Needs HOL4 `a9846ebe` and CakeML `ed31510b` with `basis`, `cv_translator` and
`compiler/backend/{x64,arm8}/proofs` built (hours, about 20 GB of memory at peak).

```sh
cd worker && Holmake liveStateProofTheory.uo liveStateArm8ProofTheory.uo liveStateLaxCompileTheory.uo
gzip -9nc liveState-x64.S > ../cake/generated/liveState-x64.S.gz   # likewise arm8 and the Lax pair
```
