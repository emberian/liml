(*
  Compiler correctness and resume by replay at the interaction-tree level
  for CakeML programs that use Eval, with no hypothesis on the tree.

  evalItreeTheory and resumeReplayEvalTheory state these results assuming
  the three-clause characterisation of the Eval tree
  (itree_of_sem_spec_goal).  oracleSpecTheory.itree_of_sem_spec proves that
  characterisation for every state, environment and program; this theory
  discharges the hypothesis.  Nothing else changes in the statements.
*)
Theory evalFinal
Ancestors
  itree itreeResidual itree_semantics itree_semanticsProps itree_semanticsEquiv
  target_itreeSem target_itreeProps backendProof backend_itreeProof
  oracleItree oracleSpec evalItree resumeReplay resumeReplayEval
Libs
  preamble

val discharge = SRULE [itree_of_sem_spec];

(* upstream's oracle_IMP_itree_preservation without s.eval_state = NONE *)
Theorem oracle_IMP_itree_preservation_eval =
  discharge evalItreeTheory.oracle_IMP_itree_preservation_eval;

(* a safe tree never fails *)
Theorem safe_itree_IMP_not_Fail =
  discharge evalItreeTheory.safe_itree_IMP_not_Fail;

(* upstream's itree_compile_correct with an Eval configuration *)
Theorem itree_compile_correct_eval =
  discharge evalItreeTheory.itree_compile_correct_eval;

Theorem itree_compile_correct_eval_tree =
  discharge evalItreeTheory.itree_compile_correct_eval_tree;

Theorem loaded_eval_prune =
  discharge resumeReplayEvalTheory.loaded_eval_prune;

Theorem resume_by_replay_eval =
  discharge resumeReplayEvalTheory.resume_by_replay_eval;

Theorem migration_prunes_source_eval =
  discharge resumeReplayEvalTheory.migration_prunes_source_eval;

(* The safety hypothesis can be discharged from "never fails", so the
   compiler theorem can be read without any interaction-tree hypothesis:
   a program that fails against no list oracle is pruned by its machine. *)
Theorem itree_compile_correct_eval_not_Fail:
  (∀xs. ¬semantics_prog
          (add_eval_state ev (FST (THE (prim_sem_env (make_ffi xs)))))
          start_env prog Fail) ∧
  compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
  backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  opt_eval_config_wf asm_conf c' ev ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
    (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms
  ⇒ prune (inr P) F (itree_semantics_eval ev prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >> irule itree_compile_correct_eval_tree >> simp[] >>
  conj_tac >- (irule not_Fail_IMP_safe_itree_eval >> simp[]) >>
  rpt $ goal_assum $ drule_at Any
QED

val _ = app (fn (n,th) => (print ("\n#### " ^ n ^ " [" ^
            String.concatWith "," (Tag.dest_tag (Thm.tag th) |> #1) ^ "]\n");
            print_thm th; print "\n"))
  [("itree_of_sem_agrees", evalItreeTheory.itree_of_sem_agrees),
   ("tree_spec_IMP_prune", evalItreeTheory.tree_spec_IMP_prune),
   ("oracle_IMP_itree_preservation_eval", oracle_IMP_itree_preservation_eval),
   ("safe_itree_IMP_not_Fail", safe_itree_IMP_not_Fail),
   ("not_Fail_IMP_safe_itree", evalItreeTheory.not_Fail_IMP_safe_itree),
   ("itree_compile_correct_eval", itree_compile_correct_eval),
   ("itree_compile_correct_eval_not_Fail", itree_compile_correct_eval_not_Fail),
   ("resume_by_replay_eval", resume_by_replay_eval),
   ("migration_prunes_source_eval", migration_prunes_source_eval),
   ("resume_image_is_log", resumeReplayEvalTheory.resume_image_is_log)];
