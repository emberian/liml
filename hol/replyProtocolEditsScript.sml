Theory replyProtocolEdits
Ancestors replyProtocolDecision replyProtocolCut replyProtocol residentCalculus list
Libs replyProtocolCompareLib

(* After receiving the first natural, either ask for indexed ground evidence
   or return its value. These guards are equivalent over every natural. *)
Definition rpe_branches_def:
  rpe_branches a b = RPRead RNat (RPIf a b
    (RPRead (RGround (RLit 8) (RAdd (RVar 0) (RLit 1))) (RPReturn RNat (RLit 4)))
    (RPReturn RNat (RVar 0)))
End

Theorem rpe_affine_edit:
  rpd_same [] [] (rpe_branches (RVar 0) (RLit 75))
    [] [] (rpe_branches (RAdd (RVar 0) (RVar 0)) (RLit 150))
Proof
  rewrite_tac[rpe_branches_def] >> replyProtocolCompareLib.COMPARE_TAC
QED

val _ = save_thm ("rpe_affine_all_words_and_cuts",
                  REWRITE_RULE [rpd_same_def] rpe_affine_edit);

(* Two correlated readings select a return that uses a literal proof.
   Missing that proof masks the difference even after the correct readings. *)
Definition rpe_late_def:
  rpe_late target v =
    let other = RPReturn RNat (RLit 0) in
    RPRead RNat (RPRead RNat (RPIf (RVar 1) (RLit target)
      (RPIf (RVar 0) (RAdd (RVar 1) (RLit 1))
        (RPReturn RNat (RLet (RKnown 8 42 77) (RLit v))) other) other))
End

val late = ``rpd_same [] [] (rpe_late 100000000000000000039 4)
                     [] [] (rpe_late 100000000000000000039 5)``;
val _ =
  case replyProtocolCompareLib.COMPARE late of
    replyProtocolCompareLib.Different {word,facts,proof,distinction,shorter,left,right} =>
      if aconv word ``[100000000000000000039;100000000000000000040:num]``
         andalso aconv facts ``[(8,42,77);(8,42,77)]:(num # num # num) list``
      then app (fn (n,th) => ignore(save_thm(n,th)))
        [("rpe_late_inequivalent",proof),("rpe_late_distinguishing_cut",distinction),
         ("rpe_late_no_shorter_word",shorter),("rpe_late_left",left),("rpe_late_right",right)]
      else raise Fail "unexpected late discriminator"
  | _ => raise Fail "expected a separating word for a correlated pair of readings";

(* Both return 1 wherever both presentations have their ground evidence.
   The empty cut observes which premise the source actually needs. *)
Definition rpe_evidence_def:
  rpe_evidence k = RPReturn RNat (RLet (RKnown 8 k 77) (RLit 1))
End

val _ =
  case replyProtocolCompareLib.COMPARE
         ``rpd_same [] [] (rpe_evidence 42) [] [] (rpe_evidence 43)`` of
    replyProtocolCompareLib.Different {word,facts,distinction,...} =>
      if null (#1(listSyntax.dest_list word)) andalso null (#1(listSyntax.dest_list facts))
      then ignore(save_thm("rpe_visible_missing_fact",distinction))
      else raise Fail "the missing premise should be visible immediately"
  | _ => raise Fail "expected distinguishable evidence demands";
