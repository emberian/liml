Theory residentFamilySyntax
Ancestors
  residentCalculus residentChecker residentFamilies list pair option combin arithmetic

(* Canonical terms of iterated dependent sums and products. Variables in
   the telescope have core ground types; higher-family results may occur
   under any number of these binders. The eliminators below specialize
   canonical code by substitution and never need an evaluator oracle. *)
Datatype:
  rf_ty = RFBase rc_ty | RFSigma rc_ty rf_ty | RFPi rc_ty rf_ty
End
Datatype:
  rf_term = RFReturn rc_term | RFPair rc_term rf_term | RFLam rc_ty rf_term
End

Definition rf_tsub_def[simp]:
  rf_tsub s (RFBase A) = RFBase (rc_tsub s A) /\
  rf_tsub s (RFSigma A B) = RFSigma (rc_tsub s A) (rf_tsub (rc_lift s) B) /\
  rf_tsub s (RFPi A B) = RFPi (rc_tsub s A) (rf_tsub (rc_lift s) B)
End

Definition rf_sub_def[simp]:
  rf_sub s (RFReturn t) = RFReturn (rc_sub s t) /\
  rf_sub s (RFPair a b) = RFPair (rc_sub s a) (rf_sub s b) /\
  rf_sub s (RFLam A t) = RFLam (rc_tsub s A) (rf_sub (rc_lift s) t)
End

Theorem rf_lift_identity[local]:
  rc_lift RVar = RVar
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem rf_lift_composition[local]:
  rc_sub (rc_lift d) o rc_lift s = rc_lift (rc_sub d o s)
Proof
  `rc_lift d o SUC = rc_ren SUC o d` by simp[FUN_EQ_THM] >>
  simp[FUN_EQ_THM] >> Cases >> simp[rc_ren_sub,rc_sub_ren]
QED

Theorem rf_sub_identity:
  (!ty. rf_tsub RVar ty = ty) /\ (!t. rf_sub RVar t = t)
Proof
  conj_tac >> Induct >> simp[rf_lift_identity]
QED

Theorem rf_tsub_comp:
  !ty s d. rf_tsub d (rf_tsub s ty) = rf_tsub (rc_sub d o s) ty
Proof
  Induct >> simp[rc_tsub_comp,rf_lift_composition]
QED

Theorem rf_sub_comp:
  !t s d. rf_sub d (rf_sub s t) = rf_sub (rc_sub d o s) t
Proof
  Induct >> simp[rc_tsub_comp,rc_sub_comp,rf_lift_composition]
QED

Theorem rf_tsub_open:
  rf_tsub s (rf_tsub (rc_one a) B) =
  rf_tsub (rc_one (rc_sub s a)) (rf_tsub (rc_lift s) B)
Proof
  simp[rf_tsub_comp,rc_one_natural]
QED

Definition rf_wf_def[simp]:
  rf_wf J G (RFBase A) = rc_wft J G A /\
  rf_wf J G (RFSigma A B) = (rc_wft J G A /\ rf_wf J (A::G) B) /\
  rf_wf J G (RFPi A B) = (rc_wft J G A /\ rf_wf J (A::G) B)
End

Inductive rf_has:
  (!G t A. rc_has J G t A ==> rf_has J G (RFReturn t) (RFBase A)) /\
  (!G a b A B. rc_has J G a A /\ rf_wf J (A::G) B /\
       rf_has J G b (rf_tsub (rc_one a) B) ==> rf_has J G (RFPair a b) (RFSigma A B)) /\
  (!G A b B. rc_wft J G A /\ rf_has J (A::G) b B ==> rf_has J G (RFLam A b) (RFPi A B))
End

Theorem rf_ground_wf_sub[local]:
  rc_wft J G A /\ rc_subok J D G s ==> rc_wft J D (rc_tsub s A)
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_substitution,rc_tsub_def]
QED

Theorem rf_wf_substitution:
  !ty G D s. rf_wf J G ty /\ rc_subok J D G s ==> rf_wf J D (rf_tsub s ty)
Proof
  Induct >> simp[] >> metis_tac[rc_subok_up,rf_ground_wf_sub]
QED

Theorem rf_substitution:
  !G t ty. rf_has J G t ty ==>
    !D s. rc_subok J D G s ==> rf_has J D (rf_sub s t) (rf_tsub s ty)
Proof
  ho_match_mp_tac rf_has_ind >> simp[] >> rpt strip_tac
  >- metis_tac[rc_substitution,rf_has_rules]
  >- (first_x_assum drule >> simp[rf_tsub_open] >>
      metis_tac[rf_has_rules,rc_substitution,rf_wf_substitution,rc_subok_up])
  >> metis_tac[rf_has_rules,rc_subok_up,rf_ground_wf_sub]
QED

Definition rf_unpair_def:
  rf_unpair (RFPair a b) = SOME (a,b) /\
  rf_unpair (RFReturn t) = NONE /\ rf_unpair (RFLam A u) = NONE
End

Definition rf_apply_def:
  rf_apply (RFLam A u) a = SOME (rf_sub (rc_one a) u) /\
  rf_apply (RFPair p q) a = NONE /\ rf_apply (RFReturn t) a = NONE
End

Theorem rf_sigma_elim:
  rf_has J G z (RFSigma A B) ==>
  ?a b. rf_unpair z = SOME (a,b) /\ rc_has J G a A /\
    rf_has J G b (rf_tsub (rc_one a) B) /\ z = RFPair a b
Proof
  strip_tac >> pop_assum (mp_tac o ONCE_REWRITE_RULE[rf_has_cases]) >> rw[] >> simp[rf_unpair_def]
QED

Theorem rf_pi_elim:
  rf_has J G f (RFPi A B) /\ rc_has J G a A ==>
  ?b. rf_apply f a = SOME b /\ rf_has J G b (rf_tsub (rc_one a) B)
Proof
  strip_tac >> qpat_x_assum `rf_has _ _ _ _` (mp_tac o ONCE_REWRITE_RULE[rf_has_cases]) >> rw[] >> simp[rf_apply_def] >>
  metis_tac[rf_substitution,rc_open_typed]
QED

Theorem rf_apply_beta:
  rf_apply (RFLam A b) a = SOME (rf_sub (rc_one a) b)
Proof
  simp[rf_apply_def]
QED
Theorem rf_unpair_beta:
  rf_unpair (RFPair a b) = SOME (a,b)
Proof
  simp[rf_unpair_def]
QED

Theorem rf_apply_substitution:
  OPTION_MAP (rf_sub s) (rf_apply f a) = rf_apply (rf_sub s f) (rc_sub s a)
Proof
  Cases_on `f` >> simp[rf_apply_def,rf_sub_comp,rc_one_natural]
QED

Theorem rf_pi_eta:
  rf_has J G f (RFPi A B) ==>
  ?b. rf_apply (rf_sub (RVar o SUC) f) (RVar 0) = SOME b /\ f = RFLam A b
Proof
  strip_tac >> pop_assum (mp_tac o ONCE_REWRITE_RULE[rf_has_cases]) >> rw[] >> simp[rf_apply_def,rf_sub_comp] >>
  `rc_sub (rc_one (RVar 0)) o rc_lift (RVar o SUC) = RVar` by
    (simp[FUN_EQ_THM] >> Cases >> simp[rc_one_def]) >>
  simp[rf_sub_identity]
QED

(* At root r, a uniform executable section takes each query q then a receipt
   p for (r,q) to the dependent package (q,p). Application specializes the
   remaining proof type before accepting the caller’s second argument. *)
Definition rf_receipt_type_def:
  rf_receipt_type r = RFPi RNat
    (RFPi (RGround (RLit r) (RVar 0))
          (RFSigma RNat (RFBase (RGround (RLit r) (RVar 0)))))
End

Definition rf_receipt_program_def:
  rf_receipt_program r = RFLam RNat (RFLam (RGround (RLit r) (RVar 0))
                                         (RFPair (RVar 1) (RFReturn (RVar 0))))
End

Definition rf_type_check_def:
  rf_type_check J G (RFBase A) = rc_type_check J G A /\
  rf_type_check J G (RFSigma A B) =
    (rc_type_check J G A /\ rf_type_check J (A::G) B) /\
  rf_type_check J G (RFPi A B) =
    (rc_type_check J G A /\ rf_type_check J (A::G) B)
End

Theorem rf_type_check_exact:
  !ty G. rf_type_check J G ty <=> rf_wf J G ty
Proof
  Induct >> simp[rf_type_check_def,rc_type_check_exact]
QED

Definition rf_check_def:
  rf_check J G (RFReturn t) ty = (case ty of RFBase A => rc_infer J G t = SOME A | _ => F) /\
  rf_check J G (RFPair a b) ty = (case ty of RFSigma A B =>
    rc_infer J G a = SOME A /\ rf_type_check J (A::G) B /\ rf_check J G b (rf_tsub (rc_one a) B)
    | _ => F) /\
  rf_check J G (RFLam A b) ty = (case ty of RFPi C B =>
    A = C /\ rc_type_check J G A /\ rf_check J (A::G) b B | _ => F)
End

Theorem rf_has_shape[local]:
  (rf_has J G (RFReturn t) ty <=> ?A. ty = RFBase A /\ rc_has J G t A) /\
  (rf_has J G (RFPair a b) ty <=> ?A B. ty = RFSigma A B /\ rc_has J G a A /\
      rf_wf J (A::G) B /\ rf_has J G b (rf_tsub (rc_one a) B)) /\
  (rf_has J G (RFLam A b) ty <=> ?B. ty = RFPi A B /\ rc_wft J G A /\ rf_has J (A::G) b B)
Proof
  rpt conj_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [rf_has_cases])) >> simp[] >> metis_tac[]
QED

Theorem rf_check_exact:
  !t G ty. rf_check J G t ty <=> rf_has J G t ty
Proof
  Induct >> rpt gen_tac >> Cases_on `ty` >>
  simp[rf_check_def,rf_has_shape,rf_type_check_exact,rc_infer_exact,rc_type_check_exact] >> metis_tac[]
QED

Theorem rf_receipt_program_typed:
  rf_has J [] (rf_receipt_program r) (rf_receipt_type r)
Proof
  rewrite_tac[GSYM rf_check_exact] >> EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentFamilySyntax");
