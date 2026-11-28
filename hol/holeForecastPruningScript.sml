Theory holeForecastPruning
Ancestors holeFutureUniform holeProtocol residentCalculus list arithmetic

(* The proof word names the surviving child whenever its sibling can
   be excluded. Both branches inherit the sign of the actual comparison. *)
Definition hfp_choices_def:
  hfp_choices i pins guards (HPLeaf h ds) = [] /\
  hfp_choices i pins guards (HPTest a b yes no) =
    if hfu_false pins guards a b then
      2*i+1 :: hfp_choices (2*i+1) pins ((F,a,b)::guards) no
    else if hfu_guard pins guards a b = SOME T then
      2*i :: hfp_choices (2*i) (hfu_learn pins a b) ((T,a,b)::guards) yes
    else
      hfp_choices (2*i) (hfu_learn pins a b) ((T,a,b)::guards) yes ++
      hfp_choices (2*i+1) pins ((F,a,b)::guards) no
End

Theorem hfp_affine_choices:
  hfp_choices 1 [] [] (HPTest (RAdd (RVar 0) (RLit 1)) (RVar 0)
                              (HPLeaf h ds) (HPLeaf j es)) = [3] /\
  hfp_choices 1 [] [] (HPTest (RAdd (RVar 0) (RVar 0)) (RLit 1)
                              (HPLeaf h ds) (HPLeaf j es)) = [3]
Proof EVAL_TAC
QED

Definition hfp_branches_def:
  hfp_branches t = hfp_choices 1 [] [] t
End
