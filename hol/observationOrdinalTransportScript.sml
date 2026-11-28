Theory observationOrdinalTransport
Ancestors observationLift observationPositions list option pair arithmetic pred_set

Definition sorank_count_def:
  sorank_count (rows : ('a # 'b) list) v = LENGTH (FILTER (λr. SND r = v) rows)
End

Definition sorank_at_def:
  sorank_at rows i = sorank_count (TAKE i rows) (SND (EL i rows))
End

(* Pair the kth source occurrence of a reading with its kth target occurrence. *)
Definition sorank_lift_def:
  sorank_lift a b i = sot_lift a b i (sorank_at a i)
End

Theorem sorank_lift_exact:
  sorank_lift a b i = SOME j <=>
  i < LENGTH a /\ j < LENGTH b /\ SND (EL i a) = SND (EL j b) /\
  sorank_at a i = sorank_at b j
Proof
  simp[sorank_lift_def,sot_lift_exact,sorank_at_def,sorank_count_def] >> metis_tac[]
QED

Theorem sorank_lift_some:
  IS_SOME (sorank_lift a b i) <=>
  i < LENGTH a /\ sorank_at a i < sorank_count b (SND (EL i a))
Proof simp[sorank_lift_def,sot_lift_some,sorank_count_def]
QED

Theorem sorank_lift_inverse:
  sorank_lift a b i = SOME j <=> sorank_lift b a j = SOME i
Proof simp[sorank_lift_exact] >> metis_tac[]
QED

Theorem sorank_lift_injective:
  sorank_lift a b i = SOME j /\ sorank_lift a b i' = SOME j ==> i = i'
Proof metis_tac[sorank_lift_inverse,SOME_11]
QED

Theorem sorank_lift_identity:
  i < LENGTH a ==> sorank_lift a a i = SOME i
Proof simp[sorank_lift_exact]
QED

Theorem sorank_lift_compose:
  sorank_lift a b i = SOME j ==> sorank_lift b c j = sorank_lift a c i
Proof
  strip_tac >> drule (iffLR sorank_lift_exact) >> strip_tac >>
  fs[sorank_lift_def] >> metis_tac[sot_same_suffix]
QED

Theorem sorank_through:
  OPTION_BIND (sorank_lift a b i) (sorank_lift b c) =
  if i < LENGTH a /\ sorank_at a i < sorank_count b (SND (EL i a))
  then sorank_lift a c i else NONE
Proof
  simp[GSYM sorank_lift_some] >> Cases_on `sorank_lift a b i` >>
  simp[] >> metis_tac[sorank_lift_compose]
QED

(* Each reading's occupied ranks form exactly the interval below its count. *)
Theorem sorank_range:
  (?i. i < LENGTH rows /\ SND (EL i rows) = v /\ sorank_at rows i = k) <=>
  k < sorank_count rows v
Proof
  `(?i. oEL k (sopos_indices rows v) = SOME i) <=>
     k < sorank_count rows v`
    by simp[oEL_THM,sopos_indices_length,sorank_count_def] >>
  pop_assum (SUBST1_TAC o SYM) >>
  simp[sopos_indices_ordinal,sorank_at_def,sorank_count_def] >> metis_tac[]
QED

Theorem sorank_total:
  (!i. i < LENGTH a ==> IS_SOME (sorank_lift a b i)) <=>
  !v. sorank_count a v <= sorank_count b v
Proof
  simp[sorank_lift_some] >> eq_tac >> rpt strip_tac
  >- (CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
      drule (iffRL sorank_range) >> strip_tac >> metis_tac[prim_recTheory.LESS_REFL]) >>
  `sorank_at a i < sorank_count a (SND (EL i a))` by metis_tac[sorank_range] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem sorank_total_both:
  ((!i. i < LENGTH a ==> IS_SOME (sorank_lift a b i)) /\
   (!j. j < LENGTH b ==> IS_SOME (sorank_lift b a j))) <=>
  !v. sorank_count a v = sorank_count b v
Proof simp[sorank_total] >> metis_tac[LESS_EQUAL_ANTISYM,LESS_EQ_REFL]
QED

Triviality sorank_total_at:
  (!v. sorank_count a v <= sorank_count b v) /\ i < LENGTH a ==>
  sorank_lift a b i = SOME (THE (sorank_lift a b i))
Proof
  strip_tac >> `IS_SOME (sorank_lift a b i)` by metis_tac[sorank_total] >>
  Cases_on `sorank_lift a b i` >> fs[]
QED

Theorem sorank_bijection:
  (!v. sorank_count a v = sorank_count b v) ==>
  BIJ (λi. THE (sorank_lift a b i)) (count (LENGTH a)) (count (LENGTH b))
Proof
  strip_tac >>
  `(!i. i < LENGTH a ==> sorank_lift a b i = SOME (THE (sorank_lift a b i))) /\
   (!j. j < LENGTH b ==> sorank_lift b a j = SOME (THE (sorank_lift b a j)))`
    by (rw[] >> irule sorank_total_at >> simp[]) >>
  simp[BIJ_DEF,INJ_DEF,SURJ_DEF] >>
  metis_tac[sorank_lift_inverse,sorank_lift_exact,SOME_11]
QED

Triviality sorank_through_at:
  (OPTION_BIND (sorank_lift a b i) (sorank_lift b c) = sorank_lift a c i) <=>
  (IS_SOME (sorank_lift a c i) ==> IS_SOME (sorank_lift a b i))
Proof
  simp[sorank_through,GSYM sorank_lift_some] >>
  Cases_on `sorank_lift a b i` >> Cases_on `sorank_lift a c i` >> simp[]
QED

(* The middle table must retain every occurrence rank both endpoints share. *)
Theorem sorank_compose_exact:
  (!i. OPTION_BIND (sorank_lift a b i) (sorank_lift b c) = sorank_lift a c i) <=>
  !v. MIN (sorank_count a v) (sorank_count c v) <= sorank_count b v
Proof
  simp[sorank_through_at,sorank_lift_some,MIN_LE] >> eq_tac >> rpt strip_tac
  >- (CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
      `?i. i < LENGTH a /\ SND (EL i a) = v /\ sorank_at a i = sorank_count b v`
        by metis_tac[sorank_range] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  `sorank_at a i < sorank_count a (SND (EL i a))` by metis_tac[sorank_range] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED
