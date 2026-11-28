(*
  display_prog passes CakeML's type inferencer, by evaluation in the logic,
  so it never reaches a type error (vatSafe's infers_safe_itree).
*)
Theory displayType
Ancestors
  displayProg vatHostProg vatProg infer infer_cv vatSafe
Libs
  preamble cv_transLib

val prog_eq =
  “display_prog”
  |> (REWR_CONV display_prog_def THENC
      REWRITE_CONV [host_prog_def, display_decs_def] THENC EVAL);

val _ = cv_trans_deep_embedding EVAL prog_eq;
val _ = cv_trans (CONV_RULE (RAND_CONV EVAL) init_config_def);

val infer_eval = cv_eval “infertype_prog init_config display_prog”;

(* fails the build if inference did not succeed *)
val _ = (same_const (fst (strip_comb (rhs (concl infer_eval))))
           “M_success : inf_env -> (inf_env, locs # mlstring) exc”)
        orelse failwith "display_prog does not type-check";

Theorem display_prog_infers:
  ∃ienv. infertype_prog init_config display_prog = M_success ienv
Proof
  simp[infer_eval]
QED

Theorem display_prog_safe:
  safe_itree P (itree_semantics display_prog)
Proof
  strip_assume_tac display_prog_infers >> drule infers_safe_itree >> simp[]
QED
