Theory residentConvertedSubstitution
Ancestors
  residentConvertedTyping residentConversion residentCalculus residentChecker list

(* A typed environment may supply a term whose inferred type is a different
   representative of the variable's instantiated dependent type. *)
Definition cv_subok_def:
  cv_subok J D G s <=>
    !i A. rc_lookup G i = SOME A ==> cv_accept J D (s i) (rc_tsub s A)
End

Theorem cv_synth_renaming:
  !G t A. cv_synth J G t A ==>
    !D f. rc_renok D G f ==> cv_synth J D (rc_ren f t) (rc_tren f A)
Proof
  ho_match_mp_tac cv_synth_ind >> simp[] >> rpt strip_tac
  >- metis_tac[rc_renok_def,cv_synth_rules]
  >- metis_tac[cv_synth_rules]
  >- metis_tac[cv_synth_rules]
  >- metis_tac[cv_synth_rules]
  >- metis_tac[cv_synth_rules,cv_type_tren,rc_tren_def]
  >> simp[rc_tren_open] >> metis_tac[cv_synth_rules,rc_renok_up]
QED

Theorem cv_accept_renaming:
  cv_accept J G t A /\ rc_renok D G f ==>
  cv_accept J D (rc_ren f t) (rc_tren f A)
Proof
  rw[cv_accept_def] >> metis_tac[cv_synth_renaming,cv_type_tren]
QED

Theorem cv_accept_weakening:
  cv_accept J G t A ==> cv_accept J (B::G) (rc_ren SUC t) (rc_tren SUC A)
Proof
  strip_tac >> `rc_renok (B::G) G SUC` by (rw[rc_renok_def] >> simp[]) >>
  metis_tac[cv_accept_renaming]
QED

Theorem cv_lift_weaken[local]:
  rc_tsub (rc_lift s) (rc_tren SUC A) = rc_tren SUC (rc_tsub s A)
Proof
  `rc_lift s o SUC = rc_ren SUC o s` by simp[FUN_EQ_THM] >>
  simp[rc_tsub_tren,rc_tren_tsub]
QED

(* X is the actual inferred type of the substituted binder. The remaining
   substitution goes under this binder even if X and A[s] differ as syntax. *)
Theorem cv_subok_lift:
  cv_subok J D G s /\ cv_type_equal X (rc_tsub s A) ==>
  cv_subok J (X::D) (A::G) (rc_lift s)
Proof
  rw[cv_subok_def] >> Cases_on `i`
  >- (gvs[cv_lift_weaken,cv_accept_def,cv_synth_shape] >>
      metis_tac[cv_type_tren])
  >> Cases_on `rc_lookup G n` >> gvs[cv_lift_weaken] >>
     metis_tac[cv_accept_weakening]
QED

Theorem cv_accept_conversion:
  cv_accept J G t A /\ cv_type_equal A B ==> cv_accept J G t B
Proof
  rw[cv_accept_def] >> metis_tac[cv_type_trans]
QED

Theorem cv_synth_accept[local]:
  cv_synth J G t A ==> cv_accept J G t A
Proof
  rw[cv_accept_def] >> metis_tac[cv_type_refl]
QED

Theorem cv_accept_nat[local]:
  cv_accept J G t RNat <=> cv_synth J G t RNat
Proof
  simp[cv_accept_def,cv_type_nat]
QED

Theorem cv_accept_seal[local]:
  cv_accept J D r RNat /\ cv_accept J D q RNat /\
  cv_accept J D p (RGround r q) ==>
  cv_accept J D (RSeal r q p) (RGround r q)
Proof
  simp[cv_accept_nat] >> rw[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_refl]
QED

Theorem cv_accept_let[local]:
  cv_synth J D t X /\ cv_accept J (X::D) u B ==>
  cv_accept J D (RLet t u) (rc_tsub (rc_one t) B)
Proof
  simp[cv_accept_def] >> metis_tac[cv_synth_rules,cv_type_tsub]
QED

Theorem cv_synth_substitution:
  !G t A. cv_synth J G t A ==>
    !D s. cv_subok J D G s ==> cv_accept J D (rc_sub s t) (rc_tsub s A)
Proof
  ho_match_mp_tac cv_synth_ind >> simp[] >> rpt strip_tac
  >- metis_tac[cv_subok_def]
  >- metis_tac[cv_synth_rules,cv_synth_accept]
  >- metis_tac[cv_accept_nat,cv_synth_rules]
  >- metis_tac[cv_synth_rules,cv_synth_accept]
  >- (irule cv_accept_seal >> metis_tac[cv_type_tsub,rc_tsub_def,cv_accept_conversion])
  >> simp[rc_tsub_open] >>
     metis_tac[cv_accept_let,cv_accept_def,cv_subok_lift]
QED

Theorem cv_substitution:
  cv_accept J G t A /\ cv_subok J D G s ==>
  cv_accept J D (rc_sub s t) (rc_tsub s A)
Proof
  strip_tac >>
  qpat_x_assum `cv_accept _ _ _ _` (strip_assume_tac o REWRITE_RULE[cv_accept_def]) >>
  metis_tac[cv_synth_substitution,cv_accept_conversion,cv_type_tsub]
QED

Theorem cv_sub_identity:
  cv_subok J G G RVar
Proof
  simp[cv_subok_def] >> metis_tac[cv_synth_rules,cv_synth_accept]
QED

Theorem cv_sub_compose:
  cv_subok J E D d /\ cv_subok J D G s ==>
  cv_subok J E G (rc_sub d o s)
Proof
  strip_tac >> simp[Once cv_subok_def] >> rpt strip_tac >>
  metis_tac[cv_substitution,cv_subok_def,rc_tsub_comp]
QED

Theorem cv_one_wk[local]:
  rc_tsub (rc_one a) (rc_tren SUC A) = A
Proof
  `rc_one a o SUC = RVar` by simp[rc_one_def,FUN_EQ_THM] >> simp[rc_tsub_tren]
QED

Theorem cv_single_substitution:
  cv_accept J G t A ==> cv_subok J G (A::G) (rc_one t)
Proof
  rw[cv_subok_def] >> Cases_on `i` >> gvs[cv_one_wk,rc_one_def] >>
  Cases_on `rc_lookup G n` >> gvs[cv_one_wk] >>
  metis_tac[cv_synth_rules,cv_synth_accept]
QED

Theorem cv_let_beta_preservation:
  cv_accept J G (RLet t u) B ==>
  cv_accept J G (rc_sub (rc_one t) u) B
Proof
  DISCH_THEN (strip_assume_tac o SIMP_RULE (srw_ss()) [cv_accept_def,cv_synth_shape]) >>
  metis_tac[cv_synth_substitution,cv_accept_conversion,cv_single_substitution,cv_synth_accept]
QED

(* Identity instantiation between pointwise-convertible telescopes. *)
Theorem cv_context_conversion:
  !G D. LIST_REL cv_type_equal G D ==> cv_subok J D G RVar
Proof
  Induct >> Cases_on `D` >> simp[cv_sub_identity] >> rpt strip_tac >>
  `rc_lift RVar = RVar` by (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
  metis_tac[cv_subok_lift,rc_tsub_id,cv_type_sym]
QED

Theorem cv_pointwise_sym[local]:
  !G D. LIST_REL cv_type_equal G D ==> LIST_REL cv_type_equal D G
Proof
  Induct >> Cases_on `D` >> simp[] >> metis_tac[cv_type_sym]
QED
Theorem cv_context_conversion_iff:
  LIST_REL cv_type_equal G D ==> (cv_accept J G t A <=> cv_accept J D t A)
Proof
  strip_tac >>
  `LIST_REL cv_type_equal D G` by metis_tac[cv_pointwise_sym] >>
  metis_tac[cv_context_conversion,cv_substitution,rc_tsub_id,rc_sub_id]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentConvertedSubstitution");
