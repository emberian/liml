(*
  keeper1_prog passes CakeML's type inferencer, by evaluation in the logic,
  so it never reaches a type error (vatSafe's infers_safe_itree), on any
  journal, including one another binary wrote.
*)
Theory keeper1Type
Ancestors
  keeper1Prog vatHostProg vatProg infer infer_cv vatSafe
Libs
  preamble cv_transLib

val prog_eq =
  “keeper1_prog”
  |> (REWR_CONV keeper1_prog_def THENC
      REWRITE_CONV [host_prog_def, keeper1_decs_def] THENC EVAL);

val _ = cv_trans_deep_embedding EVAL prog_eq;
val _ = cv_trans (CONV_RULE (RAND_CONV EVAL) init_config_def);

val infer_eval = cv_eval “infertype_prog init_config keeper1_prog”;

val _ = (same_const (fst (strip_comb (rhs (concl infer_eval))))
           “M_success : inf_env -> (inf_env, locs # mlstring) exc”)
        orelse failwith "keeper1_prog does not type-check";

Theorem keeper1_prog_infers:
  ∃ienv. infertype_prog init_config keeper1_prog = M_success ienv
Proof
  simp[infer_eval]
QED

Theorem keeper1_prog_safe:
  safe_itree P (itree_semantics keeper1_prog)
Proof
  strip_assume_tac keeper1_prog_infers >> drule infers_safe_itree >> simp[]
QED
