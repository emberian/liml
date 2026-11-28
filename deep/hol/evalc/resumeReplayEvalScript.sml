(*
  T1 with Eval: resume by replay for CakeML programs that use Eval.

  The statement is resumeReplayTheory.resume_by_replay with the source tree
  itree_semantics prog replaced by itree_semantics_eval ev prog (the tree of
  the program started with the Eval configuration ev, evalItreeTheory), and
  `loaded` replaced by loaded_eval, which adds upstream's well-formedness
  condition on ev.  It is resume_by_replay_gen applied to
  itree_compile_correct_eval_tree.

  Hypothesis.  Every theorem here that goes through the compiler theorem
  assumes itree_of_sem_spec_goal (eval_init_state ev) start_env prog, the
  three-clause characterisation of the Eval tree.  evalFinalTheory restates
  them without it, using oracleSpecTheory.itree_of_sem_spec.

  Both machines are loaded with the same ev.  When ev = SOME ci this is a
  real restriction: opt_eval_config_wf fixes ci.compiler_fun to the
  incremental compiler for the machine's asm_conf and ci.init_state to the
  compiler state c' the load produced, so A and B were loaded with the same
  incremental compiler and the same c' (in practice: the same target).  The source semantics of Eval consults that
  compiler state, so two machines with different compilers do not run the
  same source tree.  With ev = NONE there is no restriction and the tree is
  upstream's (itree_semantics_eval_NONE).
*)
Theory resumeReplayEval
Ancestors
  itree itreeResidual itree_semantics itree_semanticsProps itree_semanticsEquiv
  target_itreeSem target_itreeProps backendProof backend_itreeProof
  oracleItree evalItree resumeReplay
Libs
  preamble

(* ms is a machine state of mc in which some compilation of prog is loaded,
   and ev is a well-formed Eval configuration for that compilation *)
Definition loaded_eval_def:
  loaded_eval prog ev (mc:('a,'b,'c) machine_config) (ms:'b) ⇔
    ∃asm_conf c bytes bitmaps c' cbspace data_sp.
      compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
      backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
      mc_init_ok asm_conf c mc ∧
      opt_eval_config_wf asm_conf c' ev ∧
      installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
        (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms
End

Theorem loaded_eval_NONE:
  loaded_eval prog NONE mc ms ⇔ loaded prog mc ms
Proof
  simp[loaded_eval_def, loaded_def, opt_eval_config_wf_def]
QED

Theorem loaded_eval_prune:
  itree_of_sem_spec_goal (eval_init_state ev) start_env prog ∧
  safe_itree (inr P) (itree_semantics_eval ev prog) ∧
  loaded_eval prog ev mc ms ⇒
  prune (inr P) F (itree_semantics_eval ev prog) (machine_sem_itree (mc,ms))
Proof
  rw[loaded_eval_def] >> irule itree_compile_correct_eval_tree >> simp[] >>
  rpt $ goal_assum $ drule_at Any
QED

Theorem resume_by_replay_eval:
  itree_of_sem_spec_goal (eval_init_state ev) start_env prog ∧
  safe_itree (inr P) (itree_semantics_eval ev prog) ∧
  loaded_eval prog ev mcA msA ∧ loaded_eval prog ev mcB msB ∧
  EVERY P rs ∧ replay (mcA,msA) rs = SOME cfgA ⇒
  ∃img.
    follow (itree_semantics_eval ev prog) (MAP INR rs) = SOME img ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    ((∃cfgB.
        replay (mcB,msB) rs = SOME cfgB ∧
        prune (inr P) F img (machine_sem_itree cfgB) ∧
        asked (machine_sem_itree (mcB,msB)) (MAP INR rs) =
        asked (machine_sem_itree (mcA,msA)) (MAP INR rs)) ∨
     (∃n cfg.
        n < LENGTH rs ∧ replay (mcB,msB) (TAKE n rs) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >> irule resume_by_replay_gen >> simp[] >>
  conj_tac >> irule loaded_eval_prune >> simp[]
QED

(* Migration: "A until the pause, then B" is a pruning of the one source
   tree. *)
Theorem migration_prunes_source_eval:
  itree_of_sem_spec_goal (eval_init_state ev) start_env prog ∧
  safe_itree (inr P) (itree_semantics_eval ev prog) ∧
  loaded_eval prog ev mcA msA ∧ loaded_eval prog ev mcB msB ∧
  EVERY P rs ∧
  replay (mcA,msA) rs = SOME cfgA ∧ replay (mcB,msB) rs = SOME cfgB ⇒
  prune (inr P) F (itree_semantics_eval ev prog)
    (splice (machine_sem_itree (mcA,msA)) (MAP INR rs)
       (machine_sem_itree cfgB))
Proof
  strip_tac >>
  `prune (inr P) F (itree_semantics_eval ev prog)
     (machine_sem_itree (mcA,msA)) ∧
   prune (inr P) F (itree_semantics_eval ev prog)
     (machine_sem_itree (mcB,msB))` by (
    conj_tac >> irule loaded_eval_prune >> simp[]) >>
  irule migration_prunes_source >> simp[] >> metis_tac[]
QED

(* ---------- what the image is ----------

   Eval-free, resumeReplayTheory.resume_image_is_state says the image (the
   source residual after the replies rs) is the interaction tree of a
   concrete small-step state: store, environment, continuation stack.

   There is no such theorem here.  The Eval tree is not built from a
   small-step machine (upstream's small-step semantics has no Eval case), so
   at this level there is no first-order state to exhibit.  What can be said
   is the theorem below: the image is the subtree that the definition of
   itree_of_sem assigns to the reply log rs, i.e. the tree whose root is
   decided by running the same program, from the same initial state, against
   the list oracle holding exactly rs (evalItreeTheory.sem_node, through
   oracleItreeTheory.probe).  The image is named by (ev, prog, rs): a
   program and a reply log, not a heap.  Turning it into a heap is the work
   of a small-step (or CEK) semantics with Eval, which does not exist
   upstream. *)

Theorem follow_sem_node:
  ∀rs rs0.
    fits (sem_node st env prog rs0) (MAP INR rs) ⇒
    follow (sem_node st env prog rs0) (MAP INR rs) =
      SOME (sem_node st env prog (rs0 ++ rs))
Proof
  Induct >> rw[follow_def] >>
  strip_assume_tac (Q.INST [`rs`|->`rs0`] sem_node_cases) >>
  gvs[fits_def, follow_def] >>
  first_x_assum (qspec_then `rs0 ++ [h]` mp_tac) >> simp[] >>
  REWRITE_TAC[GSYM APPEND_ASSOC, APPEND]
QED

Theorem resume_image_is_log:
  fits (itree_semantics_eval ev prog) (MAP INR rs) ⇒
  follow (itree_semantics_eval ev prog) (MAP INR rs) =
    SOME (sem_node (eval_init_state ev) start_env prog rs)
Proof
  rw[itree_semantics_eval_def, itree_of_sem_def] >>
  drule follow_sem_node >> simp[]
QED
