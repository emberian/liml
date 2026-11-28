Theory dependentCoordinatePredicates
Ancestors
  dependentCoordinateReadout dependentCoordinateObservability dependentCoordinateFiber
  list pair option arithmetic

(* A positive report certifies a predicate when at least one old reply is
   compatible and every compatible reply satisfies it. A packet may omit
   readings. Silence carries no evidence of an undefined measurement. *)
Definition dcz_forces_def:
  dcz_forces ctx domain cs qs P <=>
    dc_candidates ctx domain cs qs <> [] /\ EVERY P (dc_candidates ctx domain cs qs)
End

Definition dcz_from_def:
  dcz_from ctx domain cs x qs <=>
    dc_chart_ok domain cs qs /\ MEM x (dc_candidates ctx domain cs qs)
End

Definition dcz_full_def:
  dcz_full ctx cs x = dco_capture (λn. dc_read ctx x cs n) (MAP FST cs)
End

Theorem dcz_full_possible:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST cs) /\ MEM x domain ==>
  (dcz_from ctx domain cs x (dcz_full ctx cs x) <=> ?k v. dc_read ctx x cs k = SOME v)
Proof
  strip_tac >> simp[dcz_from_def,dcz_full_def,dco_full_profile,dco_extends_def,
    dc_chart_ok_def,NULL_EQ,dco_capture_names,FILTER_ALL_DISTINCT,EVERY_MEM,
    FORALL_PROD,dco_capture_mem] >>
  eq_tac >> strip_tac
  >- (Cases_on `dco_capture (λn. dc_read ctx x cs n) (MAP FST cs)` >> gvs[] >>
      PairCases_on `h` >>
      `MEM (h0,h1) (dco_capture (λn. dc_read ctx x cs n) (MAP FST cs))` by simp[] >>
      fs[dco_capture_mem] >> metis_tac[]) >>
  `MEM k (MAP FST cs)` by metis_tac[dco_positive_is_named] >>
  `MEM (k,v) (dco_capture (λn. dc_read ctx x cs n) (MAP FST cs))` by simp[dco_capture_mem] >>
  metis_tac[MEM]
QED

Theorem dcz_some_reading:
  dcz_from ctx domain cs x qs ==> ?k v. dc_read ctx x cs k = SOME v
Proof
  simp[dcz_from_def,dc_chart_ok_def,NULL_EQ,dc_candidate_exact] >> strip_tac >>
  Cases_on `qs` >> gvs[] >> PairCases_on `h` >> metis_tac[MEM]
QED

(* This is directional implication of positive measurements. Even querying
   every name cannot exclude a rival that supplies additional measurements
   wherever the genuine reply is silent. *)
Theorem dcz_positive_certificate:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST cs) /\ MEM x domain ==>
  ((?qs. dcz_from ctx domain cs x qs /\ dcz_forces ctx domain cs qs P) <=>
   (?k v. dc_read ctx x cs k = SOME v) /\
   !y. MEM y domain /\ dco_extends ctx cs x y ==> P y)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (conj_tac >- metis_tac[dcz_some_reading] >>
      fs[dcz_from_def,dcz_forces_def,EVERY_MEM] >>
      metis_tac[dco_indistinguishable_target]) >>
  qexists_tac `dcz_full ctx cs x` >>
  `dcz_from ctx domain cs x (dcz_full ctx cs x)` by metis_tac[dcz_full_possible] >>
  simp[dcz_forces_def,EVERY_MEM] >> conj_tac
  >- (fs[dcz_from_def] >> metis_tac[MEM]) >>
  simp[dcz_full_def,dco_full_profile]
QED

(* An observable outcome may be recovered without identifying x. This
   includes a defined numeral and a continuation's abstention (NONE). *)
Theorem dcz_recover_observation:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST cs) /\ MEM x domain ==>
  ((?qs. dcz_from ctx domain cs x qs /\
         dck_classify project (dc_candidates ctx domain cs qs) = DCKCommon answer) <=>
    (?k v. dc_read ctx x cs k = SOME v) /\
    !y. MEM y domain /\ dco_extends ctx cs x y ==> project y = answer)
Proof
  strip_tac >> mp_tac (Q.INST [`P` |-> `λy. (project:num -> num option) y = answer`] dcz_positive_certificate) >>
  simp[dcz_forces_def,EVERY_MEM,dck_common_iff]
QED

Theorem dcz_saved_certificate_grows:
  dcz_forces ctx old cs qs P ==>
  (dcz_forces ctx (old ++ born) cs qs P <=>
   !y. MEM y born /\ (!k v. MEM (k,v) qs ==> dc_read ctx y cs k = SOME v) ==> P y)
Proof
  simp[dcz_forces_def,dc_candidates_def,FILTER_APPEND_DISTRIB,EVERY_MEM,MEM_FILTER,FORALL_PROD] >>
  metis_tac[]
QED

(* A revised packet may ask for all available readings. It repairs exactly
   those new alternatives that these readings can distinguish from x. *)
Theorem dcz_remeasure_after_growth:
  ALL_DISTINCT (old ++ born) /\ ALL_DISTINCT (MAP FST cs) /\ MEM x old /\
  (?qs. dcz_from ctx old cs x qs /\ dcz_forces ctx old cs qs P) ==>
  ((?qs. dcz_from ctx (old ++ born) cs x qs /\ dcz_forces ctx (old ++ born) cs qs P) <=>
   !y. MEM y born /\ dco_extends ctx cs x y ==> P y)
Proof
  strip_tac >>
  `ALL_DISTINCT old /\ MEM x (old ++ born)` by fs[ALL_DISTINCT_APPEND] >>
  drule_all dcz_positive_certificate >>
  `(?k v. dc_read ctx x cs k = SOME v) /\ !y. MEM y old /\ dco_extends ctx cs x y ==> P y`
    by metis_tac[dcz_positive_certificate] >>
  simp[dcz_positive_certificate,MEM_APPEND] >> metis_tac[]
QED
