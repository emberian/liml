# OPEN

Hard items still open, in programme order. A milestone counts only if it closes or narrows one of these.
"Built" means the theory compiled on a build box against HOL4 `a9846ebe` / CakeML `ed31510b` with no `cheat`.

## T1. Resume by replay

1. **Closed, with and without Eval.** Eval-free (`hol/t1/resumeReplay`): `resume_by_replay`,
   `resume_by_replay_gen`, `migration_prunes_source`, `resume_image_is_state`. With Eval (`hol/evalc/evalFinal`):
   `resume_by_replay_eval`, `migration_prunes_source_eval` over `itree_semantics_eval ev prog`, the tree of item 7.
   How deep the residual step is: given a `prune` between source and machine trees, the statement follows from
   "`prune` is closed under residuals along well-formed paths" (`prune_fits_target`, `prune_fits_source`,
   `prune_splice`), a short coinductive lemma. The proof content is in getting that `prune` (item 7) and in
   items 2 and 3.
2. **Closed for the source tree and for the journal; open for the node at machine level.** Built
   (`hol/node/vatLoop`): `vat_prog_vat_tree: vat_tree (itree_semantics vat_prog)`, `vat_prog_crash_refinement`.
   Built (`hol/safe/vatReplay`): the relation between a live run and its replay is no longer a hypothesis.
   `vrep_total`: every well-formed run of a `vat_tree` is a journalled run followed by at most two replies (the
   node was stopped after `jget` said "exhausted" and before `jput`); `vrep_sound`: the journalled run and the
   run that reads the journal back reach the same residual, the journal read is the journal written, the replay
   writes nothing and emits the same. `vat_prog_resume` (`hol/safe/vatProgResume`) and `vat_x64_arm8_resume`
   (`hol/safe/vatResumeX64Arm8`) are T1 for the shipped program with those two facts built in. Still open:
   (a) `nstep` runs the *source* tree; the node that runs `machine_sem_itree (mc,ms)` is not stated (needs a
   `crash_refinement` that tolerates `OutOfMemory`).
3. **Closed.** `hol/safe/vatSafe`: `infers_safe_itree: infertype_prog init_config prog = M_success ienv ⇒
   safe_itree P (itree_semantics prog)` for every `P`, through upstream's inference soundness, type soundness and
   the converse of upstream's `safe_itree_trace_prefix_Error`; `vat_prog_safe`. It is general: any program the
   inferencer accepts in the logic gets `safe_itree` (the display vat uses it).
4. **`loaded vat_prog mc ms`.** `vat_x64_loadable` and `vat_arm8_loadable` (`hol/compile`) prove every conjunct of
   `loaded_def` except `installed`, for the compiler evaluated in the logic, and the checked-in assembly is the
   output of that evaluation. `vat_x64_arm8_resume` has exactly these hypotheses: `is_x64_machine_config mcA`,
   `is_arm8_machine_config mcB`, the two `installed` facts for the concrete bytes, and A's replay. `installed` and
   the machine-config predicates stay assumptions about the loader and hardware, and `vat_ffi.c` is trusted to
   behave as the oracle.
5. **Out of memory. Narrowed; no bound for the vat.** Built (`hol/space/replaySpace`):
   `itree_compile_correct_exact` (if the program is `is_safe_for_space` at the limits the machine starts with,
   under every oracle that respects the calling convention, the machine tree is `prune ... T` of the source: no
   `OutOfMemory` leaf), `exact_no_oom`, `resume_by_replay_exact` (B exact, A merely got through: B gets through
   and pauses in the image, no second disjunct), `vat_prog_resume_exact`. What is false: "B needs no more than A
   plus an overhead" is not a consequence of the compiler theorem. Upstream relates memory to the source only
   through `is_safe_for_space`, a property of all runs at fixed limits; a run of A that happened not to run out
   says nothing about B, even on the same architecture with the same limits, because the theorem permits
   `OutOfMemory` at any point whenever the data-level run is not safe for space. Still open: (a)
   `is_safe_for_space` for a real resident (the demo resident's state is a closure that grows with every input,
   so it holds at no fixed limit; a bounded-state resident, or snapshots, item 8, are the ways out); (b) a
   per-path statement: safe for space along the journalled replies only, from a cost semantics of the turn.
6. **Outputs are re-emitted on replay.** The resumed machine repeats the `emit` calls of the replayed turns
   (`vrep_sound`: the emits along the live run and along the replay are equal). Exactly-once needs a sink that
   deduplicates by turn number, or a program that suppresses emits while the journal is not exhausted. Stated in
   `vatNode` as: every incarnation's output is a prefix-comparable output of `M` (`crash_refinement`,
   `mrun_chain`); the deduplicating sink is not modelled.
7. **Eval at the interaction-tree level. Closed as a theorem; the running Eval image is not yet under it.**
   Upstream's interaction-tree semantics has no Eval case and `oracle_IMP_itree_preservation` assumes
   `eval_state = NONE`. Built, no hypothesis on `eval_state` (details in `hol/eval/STATUS.md`):
   `evaluate_lext` (the big-step semantics is continuous in a list FFI oracle, through Eval);
   `itree_of_sem_spec` (`hol/eval/oracleSpec`): the tree `itree_of_sem st env prog`, read off `semantics_prog` by
   probing with list oracles, has the three-clause trace characterisation that upstream proves for `itree_of`;
   `itree_of_sem_agrees` (`hol/evalc/evalItree`): it *is* upstream's tree when `eval_state = NONE`;
   `oracle_IMP_itree_preservation_eval`, `itree_compile_correct_eval`, `itree_compile_correct_eval_not_Fail`
   (`hol/evalc/evalFinal`): upstream's `compile_correct_eval` lifted to `prune` for a program compiled with an
   Eval configuration; then item 1. Still open:
   (a) the residual of an Eval tree is named only by program and reply log (`resume_image_is_log`); there is no
   first-order state at this level, because upstream has no small-step semantics with Eval. T2 for an Eval image
   needs one.
   (b) the Eval image that runs (`vat-eval/`: the CakeML REPL, killed and resumed by FFI replay between two
   x86-64 machines) is the release compiler binary; no theorem in this tree names its bytes. The same program at
   the pinned commit comes from upstream's in-logic bootstrap; its hypotheses for `resume_by_replay_eval`
   (`compile` of the compiler program, `opt_eval_config_wf`, never-fails) are upstream theorems we have not
   built, and upstream's never-fails theorem for the REPL is stated for an FFI model without the `poll_sigint`
   call the REPL makes. See `vat-eval/DEMO.md`.
   (c) both machines share one Eval configuration, and upstream supports Eval on x64 only.
   (d) the vat program does not install residents through Eval: a vat with Eval is the compiler plus the vat,
   which is item (b)'s program with the journaling shim in front of its FFI. Not built.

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
