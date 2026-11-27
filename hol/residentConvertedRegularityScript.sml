Theory residentConvertedRegularity
Ancestors
  residentConvertedSubstitution residentConvertedTyping residentConversion
  residentCalculus residentChecker list

Theorem cv_natural_formation[local]:
  cv_wft J G (RGround r q) <=>
    cv_accept J G r RNat /\ cv_accept J G q RNat
Proof
  simp[cv_wft_def,cv_accept_def,cv_type_nat,cv_infer_exact]
QED

Theorem cv_wft_substitution:
  cv_subok J D G s /\ cv_wft J G A ==> cv_wft J D (rc_tsub s A)
Proof
  Cases_on `A` >> simp[cv_natural_formation,CONJUNCT1 cv_wft_def] >>
  metis_tac[cv_substitution,rc_tsub_def]
QED

Theorem cv_wft_weaken:
  cv_wft J G A ==> cv_wft J (B::G) (rc_tren SUC A)
Proof
  Cases_on `A` >> simp[cv_natural_formation,CONJUNCT1 cv_wft_def] >>
  metis_tac[cv_accept_weakening,rc_tren_def]
QED

Theorem cv_lookup_formed:
  !G i A. cv_wfctx J G /\ rc_lookup G i = SOME A ==> cv_wft J G A
Proof
  Induct >> simp[cv_wfctx_def] >> Cases_on `i` >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[cv_wft_weaken]
QED

Theorem cv_type_validity:
  !G t A. cv_synth J G t A ==> cv_wfctx J G ==> cv_wft J G A
Proof
  ho_match_mp_tac cv_synth_strongind >> simp[cv_wft_def,cv_infer_exact] >>
  metis_tac[cv_lookup_formed,cv_synth_rules,cv_wft_substitution,
    cv_single_substitution,cv_accept_def,cv_type_refl,cv_wfctx_def]
QED

Theorem cv_principal_has:
  cv_wfctx J G /\ cv_infer J G t = SOME A ==> cv_has J G t A
Proof
  simp[cv_infer_exact,cv_has_def,cv_accept_def] >>
  metis_tac[cv_type_validity,cv_type_refl]
QED

Theorem cv_has_substitution:
  cv_has J G t A /\ cv_wfctx J D /\ cv_subok J D G s ==>
  cv_has J D (rc_sub s t) (rc_tsub s A)
Proof
  rw[cv_has_def] >> metis_tac[cv_wft_substitution,cv_substitution]
QED

Theorem cv_decide_substitution:
  cv_decide facts G t A /\ cv_wfctx (rc_admits facts) D /\
  cv_subok (rc_admits facts) D G s ==>
  cv_decide facts D (rc_sub s t) (rc_tsub s A)
Proof
  simp[cv_finite_profile_decision] >> metis_tac[cv_has_substitution]
QED

(* A type may only enter a well-formed telescope after its index expressions
   have been checked. Equivalent telescopes can subsequently share terms. *)
Theorem cv_has_context_conversion:
  LIST_REL cv_type_equal G D /\ cv_wfctx J G /\ cv_wfctx J D ==>
  (cv_has J G t A <=> cv_has J D t A)
Proof
  rpt strip_tac >> Cases_on `A` >>
  simp[cv_has_def,cv_natural_formation,CONJUNCT1 cv_wft_def] >>
  metis_tac[cv_context_conversion_iff]
QED

(* Ordinary declarative rules. Conversion may be applied at any node of
   the derivation, including the type assigned to a let binder. *)
Definition cv_observational_type_eq_def:
  cv_observational_type_eq A B <=>
    !store e (v:num). rc_sem_type store e A v = rc_sem_type store e B v
End
Theorem cv_observational_type_eq_exact:
  cv_observational_type_eq A B <=> cv_type_equal A B
Proof
  simp[cv_observational_type_eq_def,cv_type_fully_abstract]
QED

Inductive cv_derives:
  (!G i A. rc_lookup G i = SOME A ==> cv_derives J G (RVar i) A) /\
  (!G n. cv_derives J G (RLit n) RNat) /\
  (!G a b. cv_derives J G a RNat /\ cv_derives J G b RNat ==>
     cv_derives J G (RAdd a b) RNat) /\
  (!G r q k. J r q k ==>
     cv_derives J G (RKnown r q k) (RGround (RLit r) (RLit q))) /\
  (!G r q p. cv_derives J G r RNat /\ cv_derives J G q RNat /\
     cv_derives J G p (RGround r q) ==>
     cv_derives J G (RSeal r q p) (RGround r q)) /\
  (!G t u A B. cv_derives J G t A /\ cv_derives J (A::G) u B ==>
     cv_derives J G (RLet t u) (rc_tsub (rc_one t) B)) /\
  (!G t A B. cv_derives J G t A /\
     (!r q. B = RGround r q ==> cv_derives J G r RNat /\ cv_derives J G q RNat) /\
     cv_observational_type_eq A B ==> cv_derives J G t B)
End

Theorem cv_list_refl[local]:
  !G. LIST_REL cv_type_equal G G
Proof
  Induct >> simp[cv_type_refl]
QED

Theorem cv_let_at_converted_binder:
  cv_accept J G t A /\ cv_accept J (A::G) u B ==>
  cv_accept J G (RLet t u) (rc_tsub (rc_one t) B)
Proof
  strip_tac >>
  qpat_x_assum `cv_accept _ G t A` (strip_assume_tac o REWRITE_RULE [cv_accept_def]) >>
  rename1 `cv_synth J G t X` >>
  `LIST_REL cv_type_equal (X::G) (A::G)` by simp[cv_list_refl] >>
  `cv_accept J (X::G) u B` by metis_tac[cv_context_conversion_iff] >>
  qpat_x_assum `cv_accept _ (X::_) _ _` (strip_assume_tac o REWRITE_RULE [cv_accept_def]) >>
  rw[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_tsub]
QED

Theorem cv_derives_accepted:
  !G t A. cv_derives J G t A ==> cv_accept J G t A
Proof
  ho_match_mp_tac cv_derives_ind >> rpt conj_tac
  >- (rw[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_refl])
  >- (rw[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_refl])
  >- (simp[cv_accept_def,cv_type_nat,cv_synth_shape])
  >- (rw[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_refl])
  >- (simp[cv_accept_def,cv_type_nat,cv_synth_shape] >> metis_tac[cv_type_refl])
  >- metis_tac[cv_let_at_converted_binder]
  >> metis_tac[cv_accept_conversion,cv_observational_type_eq_exact]
QED

Theorem cv_formation_from_derivations[local]:
  (!r q. B = RGround r q ==> cv_derives J G r RNat /\ cv_derives J G q RNat) ==> cv_wft J G B
Proof
  Cases_on `B` >> simp[cv_natural_formation,CONJUNCT1 cv_wft_def] >> metis_tac[cv_derives_accepted]
QED

Theorem cv_derives_formed:
  !G t A. cv_derives J G t A ==> cv_wfctx J G ==> cv_wft J G A
Proof
  ho_match_mp_tac cv_derives_strongind >> simp[cv_natural_formation,CONJUNCT1 cv_wft_def] >>
  metis_tac[cv_lookup_formed,cv_derives_accepted,cv_formation_from_derivations,cv_wfctx_def,
    cv_wft_substitution,cv_single_substitution,cv_synth_rules,cv_accept_def,cv_type_refl]
QED

Theorem cv_synth_to_derives:
  !G t A. cv_synth J G t A ==> cv_derives J G t A
Proof
  ho_match_mp_tac cv_synth_strongind >> simp[] >>
  metis_tac[cv_derives_rules,rc_ty_11,cv_observational_type_eq_exact]
QED

Theorem cv_declarative_conversion:
  cv_derives J G t A /\ cv_wft J G B /\ cv_type_equal A B ==> cv_derives J G t B
Proof
  Cases_on `B` >> rw[cv_wft_def,cv_infer_exact] >>
  metis_tac[cv_derives_rules,cv_synth_to_derives,cv_observational_type_eq_exact,rc_ty_distinct,rc_ty_11]
QED

Theorem cv_declarative_completeness:
  cv_has J G t A <=> cv_wfctx J G /\ cv_derives J G t A
Proof
  rw[cv_has_def,cv_accept_def] >>
  metis_tac[cv_derives_accepted,cv_accept_def,cv_derives_formed,
     cv_synth_to_derives,cv_declarative_conversion]
QED

Theorem cv_decide_declarative:
  cv_decide facts G t A <=> cv_wfctx (rc_admits facts) G /\
                               cv_derives (rc_admits facts) G t A
Proof
  simp[cv_finite_profile_decision,cv_declarative_completeness]
QED

(* The specification of a valid telescope also uses the declarative rules.
   Consequently the right-hand side has no dependency on type inference,
   the finite basis test or the validation functions for telescopes. *)
Definition cv_declarative_context_def:
  cv_declarative_context J [] = T /\
  cv_declarative_context J (A::G) =
    (cv_declarative_context J G /\
     !r q. A = RGround r q ==> cv_derives J G r RNat /\ cv_derives J G q RNat)
End

Theorem cv_declarative_formation:
  cv_wft J G A <=>
    !r q. A = RGround r q ==> cv_derives J G r RNat /\ cv_derives J G q RNat
Proof
  Cases_on `A` >> simp[cv_wft_def,cv_infer_exact] >>
  metis_tac[cv_derives_accepted,cv_accept_def,cv_type_nat,cv_synth_to_derives]
QED

Theorem cv_declarative_context_exact:
  !G. cv_declarative_context J G <=> cv_wfctx J G
Proof
  Induct >> simp[cv_declarative_context_def,cv_wfctx_def,cv_declarative_formation]
QED

Theorem cv_decide_complete:
  cv_decide facts G t A <=> cv_declarative_context (rc_admits facts) G /\
                            cv_derives (rc_admits facts) G t A
Proof
  simp[cv_decide_declarative,cv_declarative_context_exact]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentConvertedRegularity");
