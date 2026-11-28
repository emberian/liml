(*
  The board program passes CakeML's type inferencer, by evaluation in the logic.
*)
Theory boardType
Ancestors
  boardProg infer infer_cv
Libs
  preamble cv_transLib

val _ = cv_trans_deep_embedding EVAL board_prog_def;
val _ = cv_trans (CONV_RULE (RAND_CONV EVAL) init_config_def);

val infer_eval = cv_eval “infertype_prog init_config board_prog”;

(* fails the build if inference did not succeed *)
val _ = (same_const (fst (strip_comb (rhs (concl infer_eval))))
           “M_success : inf_env -> (inf_env, locs # mlstring) exc”)
        orelse failwith "board_prog does not type-check";

Theorem board_prog_infertype = infer_eval;

Theorem board_prog_infers:
  ∃ienv. infertype_prog init_config board_prog = M_success ienv
Proof
  simp[board_prog_infertype]
QED
