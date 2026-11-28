# OPEN

Hard items still open, in programme order. A milestone counts only if it closes or narrows one of these.
"Built" means the theory compiled on hbox against HOL4 `a9846ebe` / CakeML `ed31510b` with no `cheat`.

## T1. Resume by replay

1. **Closed (Eval-free).** Built against upstream `backend_itreeProofTheory`: `resume_by_replay`,
   `resume_by_replay_gen`, `migration_prunes_source`, `resume_image_is_state` (`hol/t1/resumeReplay`) and
   `vat_resume_gen`, `vat_resume` (`hol/t1/vatResume`). Only the `DISK_THM` tag. How deep it is: given
   `itree_compile_correct`, the statement follows from "`prune` is closed under residuals along well-formed
   paths" (`prune_fits_target`, `prune_fits_source`, `prune_splice`). That is a short coinductive-relation lemma,
   not a new compiler result. The parts with real proof content are items 2 and 7.
2. **Closed for the source tree; open at machine level.** Built (`hol/node/vatLoop`):
   `vat_prog_vat_tree: vat_tree (itree_semantics vat_prog)` and `vat_prog_crash_refinement`. The proof runs the
   declarations by evaluating CakeML's small-step function to the first loop entry (48 steps), then a coinduction
   over the event loop whose invariant says the resident state, a CakeML closure built by the inputs so far, is a
   total pure function on bytes (`good`). Still open: (a) `nstep` runs the *source* tree; the node that runs the
   *machine* tree `machine_sem_itree (mc,ms)` is not connected to it (needs T1's `prune`, and a version of
   `crash_refinement` that tolerates `OutOfMemory`); (b) `vat_resume` takes the relation `replays` between the live
   and the replayed answer lists as a hypothesis; it should be derived from `vat_tree` and the journal contents.
3. **`safe_itree` for `vat_prog`** (the program never reaches a type error) is still a hypothesis. Narrowed:
   `hol/compile/vatType` proves the inferencer accepts `vat_prog` (`vat_prog_infers`). Open: the step from there
   through upstream's inference soundness and type soundness to `safe_itree (inr P) (itree_semantics vat_prog)`.
4. **`loaded vat_prog mc ms`.** Narrowed: `vat_x64_loadable` and `vat_arm8_loadable` (`hol/compile`) prove every
   conjunct of `loaded_def` except `installed`, for the compiler evaluated in the logic, and the checked-in
   assembly is the output of that evaluation. `installed` and the machine-config predicates stay assumptions about
   the loader and hardware, and `vat_ffi.c` is trusted to behave as the oracle. The release `cake` binary's output
   was not byte-equal to the in-logic output and is not used.
5. **Out of memory.** `prune ... F` lets the target stop with `OutOfMemory` at any point, and the replaying machine
   may run out during replay (the second disjunct of `resume_by_replay`). Nothing bounds this. Narrowing it needs
   `is_safe_for_space` for the vat program, or a heap budget carried in the image.
6. **Outputs are re-emitted on replay.** The resumed machine repeats the `emit` calls of the replayed turns
   (`asked` is equal on both machines). Exactly-once needs a sink that deduplicates by turn number, or a program
   that suppresses emits while the journal is not exhausted. Stated in `vatNode` as: every incarnation's output is
   a prefix-comparable output of `M` (`crash_refinement`, `mrun_chain`); the deduplicating sink is not modelled.
7. **Eval.** Upstream's interaction-tree semantics has no Eval case, and `oracle_IMP_itree_preservation` assumes
   `eval_state = NONE`. Route taken: build the tree of an Eval program from the big-step semantics by probing it
   with list oracles, which needs `evaluate` to be continuous in the FFI oracle. Status in `hol/eval/STATUS.md`.
   Upstream supports Eval on x64 only, so with Eval both machines are x64.

## T2. Snapshot equals replay

8. Not started. `resume_image_is_state` says the residual after any nonempty replay is `interp` of a concrete
   small-step state (store, stamps, environment, continuation stack); that state is what a source-level snapshot
   would serialise. Replay cost is linear in the journal until this exists.

## T3. The cluster refines one sequential machine

9. **One node only.** `crash_refinement` covers one vat, a durable journal, live inputs and crashes at any step.
   Open: the journal write is atomic in the model (a torn record is handled only in C); output commit with a
   modelled sink; a network; more than one vat; migration with messages in flight; liveness.
10. `M` (`mrun`) is a run of one tree on a list of records. The multi-vat machine with a bag of deliveries and its
    closure under exchanging independent turns is not defined.

## T4. Theorems as values across vats

11. Not started. Needs item 7 (Candle's REPL uses Eval) and item 10.

## The display

12. `hol/display`, `hol/displayProg`, `hol/displayc`, `display/`: the compositor vat. What is proved and what
    is open is root `OPEN.md` item O21. Proof-level notes: `display_vat_frame` goes through
    `host_prog_mrun`; the resume theorem is `vat_tree_resume` at `display_prog` with `display_prog_safe`
    from the inferencer. `hol/net/interactionNetScript.sml` is a link to `hol/interactionNetScript.sml` so
    that `deep/` builds it without building `hol/`.
