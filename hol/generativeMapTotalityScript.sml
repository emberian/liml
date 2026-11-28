Theory generativeMapTotality
Ancestors generativeMap generativeFrame generativeScopeOwnership list arithmetic option

Theorem gms_slot_witness:
  gms_fits env dst m /\ gf_at env i = SOME s ==>
  ?t. gf_at dst (gms_index m i) = SOME t /\ gms_aligned env dst m s t
Proof
  strip_tac >> fs[gms_fits_exact] >>
  first_x_assum (qspec_then `i` mp_tac) >>
  imp_res_tac gms_at_bound >> simp[]
QED

Theorem gms_source_owner:
  gf_scope rows [] = SOME env /\ gf_at env k = SOME (GFName id a) ==>
  k = gms_owner env id
Proof strip_tac >> imp_res_tac gf_scope_name_ordinal >> simp[gms_owner_def] >> decide_tac
QED

(* Each original valid selection remains well-typed after substituting, even
   when the same receiving name replaces multiple original declarations. *)
Theorem gms_select_total:
  gf_scope rows [] = SOME env /\ gms_fits env dst m /\
  gf_select env k p = SOME (id,a,w) ==>
  ?target_id key ticket. gf_select dst (gms_index m k) (gms_index m p) = SOME (target_id,key,ticket)
Proof
  simp[gf_select_exact] >> strip_tac >>
  `k = gms_owner env id` by metis_tac[gms_source_owner] >>
  `?t. gf_at dst (gms_index m p) = SOME t /\ gms_aligned env dst m (GFTicket id a w) t`
    by metis_tac[gms_slot_witness] >>
  Cases_on `t` >> fs[gms_aligned_def] >> metis_tac[]
QED

Theorem gms_incoming_valid:
  IS_SOME (gf_compile env k p (SUC d) 0) <=>
  ?id a w. gf_select env k p = SOME (id,a,w) /\ gf_at env d = SOME (GFName id a)
Proof
  simp[gf_compile_def] >> BasicProvers.every_case_tac >> gvs[]
QED

Theorem gms_captured_valid:
  IS_SOME (gf_compile env k p (SUC d) (SUC c)) <=>
  (?id a w. gf_select env k p = SOME (id,a,w)) /\
  (?oid b t. gf_select env d c = SOME (oid,b,t))
Proof
  simp[gf_compile_def] >> BasicProvers.every_case_tac >> gvs[]
QED

Theorem gms_total:
  gf_scope rows [] = SOME env /\ gms_fits env dst m /\ gf_compile env k p d c = SOME plan ==>
  IS_SOME (gf_compile dst (gms_index m k) (gms_index m p) (gms_lift m d) (gms_lift m c))
Proof
  strip_tac >>
  `IS_SOME (gf_compile env k p d c)` by simp[] >>
  `0 < d` by metis_tac[gms_compile_bounds] >>
  Cases_on `d` >> gvs[gms_lift_def] >>
  Cases_on `c` >> fs[gms_lift_def,gms_incoming_valid,gms_captured_valid]
  >- (
    `gf_at env k = SOME (GFName id a)` by metis_tac[gf_select_exact] >>
    `k = n` by metis_tac[gms_source_owner] >>
    drule_all gms_select_total >> metis_tac[gf_select_exact]) >>
  metis_tac[gms_select_total]
QED

Theorem gms_specialization_exact:
  IS_SOME (gms_specialize m suffix new (k,p,d,c,h,path,old)) <=>
  ?env dst plan. gf_scope old [] = SOME env /\ gf_scope new [] = SOME dst /\
                 gf_compile env k p d c = SOME plan /\ gms_fits env dst m
Proof
  Cases_on `gf_scope old []` >> simp[gms_specialize_def] >>
  Cases_on `gf_scope new []` >> simp[] >>
  Cases_on `gf_compile x k p d c` >> simp[] >>
  rw[] >> gvs[] >> metis_tac[gms_total]
QED

(* All current-cut declarations are checked by ordinary issue, including
   additional target tickets outside the range of the saved substitution. *)
Theorem gms_paid_image:
  gms_fits env dst m /\ EVERY (gf_paid fs h) dst ==>
  EVERY (gf_paid fs h) (gms_pull dst m)
Proof
  strip_tac >> fs[EVERY_EL] >> rw[] >>
  `n < LENGTH m` by fs[gms_pull_def] >>
  `gf_at (gms_pull dst m) n = gf_at dst (gms_index m n)` by metis_tac[gms_pull_at] >>
  `n < LENGTH env` by fs[gms_fits_exact] >>
  `?a b. gf_at env n = SOME a /\ gf_at dst (gms_index m n) = SOME b /\ gms_aligned env dst m a b`
    by metis_tac[gms_fits_exact] >>
  `gms_index m n < LENGTH dst` by metis_tac[gms_at_bound] >>
  `EL n (gms_pull dst m) = EL (gms_index m n) dst` by fs[gms_at_el] >> simp[]
QED
