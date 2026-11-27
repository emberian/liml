Theory residentFamilyEvaluation
Ancestors
  residentFamilyInterpretation residentFamilySyntax residentChecker residentCalculus option pair combin list arithmetic

(* A source may eliminate the result of another source. Checked canonical
   introductions start a spine; every application specializes its codomain. *)
Datatype:
  fe_src = FEAnn rf_ty rf_term | FEApp fe_src rc_term | FEFst fe_src | FESnd fe_src
End

Definition fe_invoke_def:
  fe_invoke J G a (RFLam C b, RFPi A B) =
    (if rc_infer J G a = SOME A then
       SOME (rf_sub (rc_one a) b, rf_tsub (rc_one a) B) else NONE) /\
  fe_invoke J G a _ = NONE
End
Definition fe_first_def:
  fe_first (RFPair a b, RFSigma A B) = SOME (RFReturn a, RFBase A) /\
  fe_first _ = NONE
End
Definition fe_second_def:
  fe_second (RFPair a b, RFSigma A B) = SOME (b,rf_tsub (rc_one a) B) /\
  fe_second _ = NONE
End

Definition fe_run_def:
  fe_run J G (FEAnn ty v) = (if rf_check J G v ty then SOME (v,ty) else NONE) /\
  fe_run J G (FEApp f a) = OPTION_BIND (fe_run J G f) (fe_invoke J G a) /\
  fe_run J G (FEFst p) = OPTION_BIND (fe_run J G p) fe_first /\
  fe_run J G (FESnd p) = OPTION_BIND (fe_run J G p) fe_second
End

Inductive fe_evaluates:
  (!G v ty. rf_has J G v ty ==> fe_evaluates J G (FEAnn ty v) v ty) /\
  (!G f C b A B a.
  fe_evaluates J G f (RFLam C b) (RFPi A B) /\ rc_has J G a A ==>
  fe_evaluates J G (FEApp f a) (rf_sub (rc_one a) b) (rf_tsub (rc_one a) B)) /\
  (!G p a b A B.
  fe_evaluates J G p (RFPair a b) (RFSigma A B) ==>
  fe_evaluates J G (FEFst p) (RFReturn a) (RFBase A)) /\
  (!G p a b A B.
  fe_evaluates J G p (RFPair a b) (RFSigma A B) ==>
  fe_evaluates J G (FESnd p) b (rf_tsub (rc_one a) B))
End

Theorem fe_invocation_result[local]:
  fe_invoke J G a (u,t) = SOME (v,ty) <=>
  ?C b A B. u = RFLam C b /\ t = RFPi A B /\ rc_has J G a A /\
    v = rf_sub (rc_one a) b /\ ty = rf_tsub (rc_one a) B
Proof
  Cases_on `u` >> Cases_on `t` >> simp[fe_invoke_def,rc_infer_exact,AllCaseEqs()] >> metis_tac[]
QED
Theorem fe_first_result[local]:
  fe_first (u,t) = SOME (v,ty) <=>
  ?a b A B. u = RFPair a b /\ t = RFSigma A B /\ v = RFReturn a /\ ty = RFBase A
Proof
  Cases_on `u` >> Cases_on `t` >> simp[fe_first_def] >> metis_tac[]
QED
Theorem fe_second_result[local]:
  fe_second (u,t) = SOME (v,ty) <=>
  ?a b A B. u = RFPair a b /\ t = RFSigma A B /\ v = b /\ ty = rf_tsub (rc_one a) B
Proof
  Cases_on `u` >> Cases_on `t` >> simp[fe_second_def] >> metis_tac[]
QED

Theorem fe_evaluates_shape[local]:
  (fe_evaluates J G (FEAnn B u) v ty <=> rf_has J G u B /\ v=u /\ ty=B) /\
  (fe_evaluates J G (FEApp f a) v ty <=>
   ?C b A B. fe_evaluates J G f (RFLam C b) (RFPi A B) /\ rc_has J G a A /\
          v = rf_sub (rc_one a) b /\ ty = rf_tsub (rc_one a) B) /\
  (fe_evaluates J G (FEFst p) v ty <=>
   ?a b A B. fe_evaluates J G p (RFPair a b) (RFSigma A B) /\ v=RFReturn a /\ ty=RFBase A) /\
  (fe_evaluates J G (FESnd p) v ty <=>
   ?a b A B. fe_evaluates J G p (RFPair a b) (RFSigma A B) /\ v=b /\ ty=rf_tsub (rc_one a) B)
Proof
  rpt conj_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [fe_evaluates_cases])) >>
  simp[] >> metis_tac[]
QED

Theorem fe_run_exact:
  !e G v ty. fe_run J G e = SOME (v,ty) <=> fe_evaluates J G e v ty
Proof
  Induct >> rpt gen_tac >>
  simp[fe_run_def,fe_evaluates_shape,rf_check_exact,pairTheory.EXISTS_PROD,
       fe_invocation_result,fe_first_result,fe_second_result,AllCaseEqs()] >> metis_tac[]
QED

Theorem fe_application_typed[local]:
  rf_has J G (RFLam C b) (RFPi A B) /\ rc_has J G a A ==>
  rf_has J G (rf_sub (rc_one a) b) (rf_tsub (rc_one a) B)
Proof
  strip_tac >> drule_all rf_pi_elim >> simp[rf_apply_def]
QED
Theorem fe_components_typed[local]:
  rf_has J G (RFPair a b) (RFSigma A B) ==>
  rc_has J G a A /\ rf_has J G b (rf_tsub (rc_one a) B)
Proof
  strip_tac >> drule rf_sigma_elim >> simp[rf_unpair_def]
QED
Theorem fe_type_preservation:
  !G e v ty. fe_evaluates J G e v ty ==> rf_has J G v ty
Proof
  ho_match_mp_tac fe_evaluates_ind >> metis_tac[fe_application_typed,fe_components_typed,rf_has_rules]
QED
Theorem fe_run_checked_result:
  fe_run J G e = SOME (v,ty) ==> rf_check J G v ty
Proof
  metis_tac[fe_run_exact,fe_type_preservation,rf_check_exact]
QED
Theorem fe_deterministic:
  fe_evaluates J G e a A /\ fe_evaluates J G e b B ==> a=b /\ A=B
Proof
  simp[GSYM fe_run_exact] >> metis_tac[optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Definition fe_sub_def[simp]:
  fe_sub s (FEAnn ty v) = FEAnn (rf_tsub s ty) (rf_sub s v) /\
  fe_sub s (FEApp f a) = FEApp (fe_sub s f) (rc_sub s a) /\
  fe_sub s (FEFst p) = FEFst (fe_sub s p) /\
  fe_sub s (FESnd p) = FESnd (fe_sub s p)
End

Theorem fe_sub_id:
  !e. fe_sub RVar e = e
Proof
  Induct >> simp[rf_sub_identity]
QED
Theorem fe_sub_comp:
  !e s d. fe_sub d (fe_sub s e) = fe_sub (rc_sub d o s) e
Proof
  Induct >> simp[rc_sub_comp,rf_sub_comp,rf_tsub_comp]
QED
Theorem fe_term_open[local]:
  rf_sub s (rf_sub (rc_one a) b) =
  rf_sub (rc_one (rc_sub s a)) (rf_sub (rc_lift s) b)
Proof
  simp[rf_sub_comp,rc_one_natural]
QED

Theorem fe_substitution:
  !G e v ty. fe_evaluates J G e v ty ==> !D s. rc_subok J D G s ==>
    fe_evaluates J D (fe_sub s e) (rf_sub s v) (rf_tsub s ty)
Proof
  ho_match_mp_tac fe_evaluates_ind >> simp[] >> rpt strip_tac
  >- metis_tac[rf_substitution,fe_evaluates_rules]
  >- (simp[fe_term_open,rf_tsub_open] >> metis_tac[rc_substitution,fe_evaluates_rules])
  >- metis_tac[fe_evaluates_rules]
  >> simp[rf_tsub_open] >> metis_tac[fe_evaluates_rules]
QED
Theorem fe_run_substitution:
  fe_run J G e = SOME (v,ty) /\ rc_subok J D G s ==>
  fe_run J D (fe_sub s e) = SOME (rf_sub s v,rf_tsub s ty)
Proof
  metis_tac[fe_run_exact,fe_substitution]
QED
Theorem fe_beta:
  rf_has J G (RFLam A b) (RFPi A B) /\ rc_has J G a A ==>
  fe_run J G (FEApp (FEAnn (RFPi A B) (RFLam A b)) a) =
     SOME (rf_sub (rc_one a) b,rf_tsub (rc_one a) B)
Proof
  simp[fe_run_exact,fe_evaluates_shape] >> metis_tac[]
QED

(* An independent semantics for a source spine pushes observations inward.
   It does not call the checker or the normalizer. A source application
   demands the denotation of its argument from the source in function position. *)
Definition fe_observe_def:
  fe_observe J r (FEAnn ty v) path = rf_observe J r v path /\
  fe_observe J r (FEApp f a) path = fe_observe J r f (RFAt (rc_eval r a)::path) /\
  fe_observe J r (FEFst p) path =
    (if path = [] then fe_observe J r p [RFHead] else NONE) /\
  fe_observe J r (FESnd p) path = fe_observe J r p (RFTail::path)
End

Theorem fe_call_observation[local]:
  rf_has J G (RFLam C b) (RFPi A B) /\ rc_has J G a A /\ rc_sem_env J G r ==>
  !path. rf_observe J r (rf_sub (rc_one a) b) path =
    rf_observe J r (RFLam C b) (RFAt (rc_eval r a)::path)
Proof
  strip_tac >> drule_all rf_call_observation >> simp[rf_apply_def]
QED

Theorem fe_observational_normalization:
  !G e v ty. fe_evaluates J G e v ty ==> !r path. rc_sem_env J G r ==>
     fe_observe J r e path = rf_observe J r v path
Proof
  ho_match_mp_tac fe_evaluates_strongind >> simp[fe_observe_def] >> rpt strip_tac
  >- metis_tac[fe_type_preservation,fe_call_observation]
  >- (Cases_on `path` >> simp[rf_observe_def] >> res_tac >> fs[rf_observe_def])
  >> res_tac >> fs[rf_observe_def]
QED

Theorem fe_source_denotation:
  fe_run J G e = SOME (v,ty) /\ rc_sem_env J G r ==>
  rf_valid J r ty (fe_observe J r e)
Proof
  strip_tac >> `fe_observe J r e = rf_observe J r v` by
    (simp[FUN_EQ_THM] >> metis_tac[fe_run_exact,fe_observational_normalization]) >>
  metis_tac[fe_run_exact,rf_observation_soundness,fe_type_preservation]
QED

(* Both receipts are admissible in this ledger. Only the receipt whose
   statement is the specialized argument type can enter this application. *)
Definition fe_ledger_def:
  fe_ledger r q w <=> r = 101 /\ (q = 13 \/ q = 14) /\ w = 23
End
Definition fe_package_def:
  fe_package p = FEApp (FEApp (FEAnn (rf_receipt_type 101) (rf_receipt_program 101))
                                (RLit 13)) p
End
Theorem fe_receipt_execution:
  fe_run fe_ledger [] (FEFst (fe_package (RKnown 101 13 23))) =
      SOME (RFReturn (RLit 13),RFBase RNat) /\
  fe_run fe_ledger [] (FESnd (fe_package (RKnown 101 13 23))) =
      SOME (RFReturn (RKnown 101 13 23),RFBase (RGround (RLit 101) (RLit 13))) /\
  rc_infer fe_ledger [] (RKnown 101 14 23) = SOME (RGround (RLit 101) (RLit 14)) /\
  fe_run fe_ledger [] (FESnd (fe_package (RKnown 101 14 23))) = NONE
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentFamilyEvaluation");
