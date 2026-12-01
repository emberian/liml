# The state worker

One long-lived process per interaction graph or store. It keeps the slot board (binding epochs, cursors,
values), the grant law, guarded targets and custody heads, and answers one request at a time. It is a vat: the
same journaling shim and host loop as every other vat in `deep/`, with the worker as its resident. The Python
client is `cake/liveStateBackend.py`; what that Python is still trusted for is in `TRUST-PYTHON.md`.

## What is proved, in order

| Theory | Theorem | Says |
|---|---|---|
| `hol/liveStateScript.sml` | `ws_threading` | `ws_abs (ws_exec F st calls) = FOLDL hol_step (ws_abs st) calls`: any sequence of calls folds the steps of `interactionNet` (`irewire`, `ideliver`), `regraftGuard` (`set_policy`, `regraft_step`) and `endpointCustody` (`ec_step`). |
| same | `wire_replaced_route_never_reappears`, `wire_revoked_provider_stays_silent`, `wire_revoked_token_never_resurrects`, `wire_custody_epoch_spent` | The epoch and revocation theorems restated on reply words, after an arbitrary later call sequence. |
| same | `ws_resume_exact`, `wire_resume_replies` | Request 13 answers with the whole state as saved items and request 14 installs them. For every reachable state `st` (`ws_reachable_wf`): `ws_abs (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) = ws_abs st`, and that fresh worker's replies to any later calls (other than 13 itself) equal `ws_run F st calls`. |
| same | `wire_revocation_survives_resume`, `wire_revoked_token_dead_after_resume` | A provider revoked before the snapshot stays silent in the resumed worker until granted anew; a token captured before a revocation is refused after any calls, a snapshot, a resume and any calls after it. A fork is a second fresh worker loading the same answer. |
| same | `wire_ungranted_name_cannot_write` | A guarded write (request 7) under a name whose law was never edited is refused: writing needs a grant that was made. |
| `deep/hol/wstate/wsTurnScript.sml` | `wparse_show`, `ws_vat_replies` | The resident reads back the words a sender writes. However a sender's request lines are cut into 64-byte records, the messages the resident emits are the replies of `ws_run` to those requests and its worker state is `ws_exec` of them. |
| `deep/hol/wstate/wsVatScript.sml` | `ws_vat_host_tree` | `host_tree wres_turn_str wres_init_st wres_boot (itree_semantics ws_vat_prog)`: the program's interaction tree is the journaling vat whose resident is the translated worker. In that tree a turn's replies are emitted before the next record is asked for. |
| same | `ws_vat_serves` | On a journal that carries request lines `reqs`, the sequential machine emits exactly `MAP (\rep. MAP n2w (waddr s (wshow rep))) (ws_run F ws_init reqs)` and is then the vat whose worker state is `ws_exec F ws_init reqs`. |
| same | `ws_vat_crash_refinement` | One node, a durable journal, crashes at any step: every incarnation's output is a prefix of the resident folded over a prefix of the journal. |
| `deep/hol/wstatec/wsVatTypeScript.sml` | `ws_vat_prog_safe` | The inferencer accepts the program (evaluated in the logic), so it never reaches a type error. |
| `deep/hol/wstatec/wsVatCompile{X64,Arm8}Script.sml` | `ws_vat_*_compiled_thm`, `ws_vat_*_loadable` | The CakeML compiler evaluated inside HOL on `ws_vat_prog`. It writes the `.S` file that ships. |
| `deep/hol/wstatec/wsVatMachineScript.sml` | `ws_vat_x64_serves`, `ws_vat_arm8_serves` | For installed code on an x64 or arm8 machine: `?t. host_tree wres_turn_str wres_init_st wres_boot t /\ prune (K T) F t (machine_sem_itree (mc,ms))`. The machine does what that vat does, or stops early with `OutOfMemory`. |
| same | `ws_vat_x64_arm8_resume` | Resume by replay for this program from the x64 binary to the arm8 binary. |

There is no hand-written adapter in this worker: the parser, the reassembly of a request that spans records,
the printer and the loop are in the program the theorems are about. The earlier standard-input build of the
same step function (`main_whole_prog_spec`, `liveState_*_replies`) is deleted: its file-system model fixed the
whole input up front and could not say that a reply precedes the next request. The eleven older stateless
workers still use `cake/harness.cml` and the release compiler binary.

`ws_lax_vat_prog` is a test-only twin with every check accepting, used by `tests/always_accept.py`. No theorem
about the worker mentions it.

## Trusted without proof

1. The HOL4 kernel, Poly/ML, and the definitions of CakeML's semantics and the x64/ARMv8 machine models.
2. The hypotheses of the machine-level theorems: `installed ... ms` (the linker and loader put the code and data
   where the theorem assumes) and `is_x64_machine_config mc` / `is_arm8_machine_config mc`.
3. The `ws` link of `machine/` (Rust; it replaced `deep/wstate/ws_ffi.c`; design/MACHINE.md section 15): that `recv` returns bytes of standard input in order, `emit`
   writes its bytes to standard output, and the journal has the single-cursor behaviour the FFI oracle of the
   theorems assumes. It does not parse or decide anything. The Rust compiler, the system assembler and linker, the
   operating system and the hardware.
4. That the `.S` printed from the proved byte list is the file in `cake/generated/` (gzip, `scp`, git).
5. Out of memory: the machine may stop early. The client treats a dead worker as an error. Replay cost and
   journal length are linear in the number of requests; nothing bounds them.
6. Replies to journalled requests are produced again on replay. The link does not write them to the pipe
   (the client that asked is gone), so a request whose reply was lost in a crash is not answered twice, but the
   client must ask again to learn what happened; requests are not idempotent in general.
7. A snapshot is the answer to request 13 and is installed with request 14; the theorems cover an image that is
   returned unmodified to a worker that has done nothing. An edited image is not detected, and neither is an
   edited journal: whoever can write one chooses the state it installs.
8. Request 13 lists entries in the order they were first written, so its own reply is not a function of the
   abstract state; `wire_resume_replies` excludes it.
9. The theorems are stated for one sender. The resident keeps a separate unfinished line per sender, but
   `ws_vat_serves` does not yet describe records of several senders interleaved.

## Rebuild

Needs HOL4 `a9846ebe` and CakeML `ed31510b` built through `backend_itreeProof`, the x64 and arm8 backend
proofs and `cv_translator`.

```sh
cd hol && Holmake liveStateTheory.uo
cd deep/hol/wstate && Holmake --no_prereqs
cd deep/hol/wstatec && Holmake --no_prereqs
gzip -9nc wsvat.x64.S > ../../../cake/generated/wsvat-x64.S.gz   # likewise arm8 and the wsvatLax pair
```
