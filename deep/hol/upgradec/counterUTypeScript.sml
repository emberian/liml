(*
  counterU_prog passes CakeML's type inferencer, by evaluation in the logic,
  so it never reaches a type error (vatSafe's infers_safe_itree), on any
  journal, including one another binary wrote.
*)
Theory counterUType
Ancestors
  counterUProg vatHostProg vatProg infer infer_cv vatSafe
Libs
  preamble cv_transLib

val prog_eq =
  “counterU_prog”
  |> (REWR_CONV counterU_prog_def THENC
      REWRITE_CONV [host_prog_def, counterU_decs_def] THENC EVAL);

val _ = cv_trans_deep_embedding EVAL prog_eq;
val _ = cv_trans (CONV_RULE (RAND_CONV EVAL) init_config_def);

val infer_eval = cv_eval “infertype_prog init_config counterU_prog”;

val _ = (same_const (fst (strip_comb (rhs (concl infer_eval))))
           “M_success : inf_env -> (inf_env, locs # mlstring) exc”)
        orelse failwith "counterU_prog does not type-check";

Theorem counterU_prog_infers:
  ∃ienv. infertype_prog init_config counterU_prog = M_success ienv
Proof
  simp[infer_eval]
QED

Theorem counterU_prog_safe:
  safe_itree P (itree_semantics counterU_prog)
Proof
  strip_assume_tac counterU_prog_infers >> drule infers_safe_itree >> simp[]
QED
