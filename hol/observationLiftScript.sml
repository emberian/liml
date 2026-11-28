Theory observationLift
Ancestors observationPositions scopedObservationTable list option pair arithmetic pred_set

(* Source and destination can name unrelated candidates. The filter selects
   every matching target occurrence in target order, including duplicates. *)
Definition sot_lift_def:
  sot_lift source target position choice =
    OPTION_BIND (oEL position source) (λrow. oEL choice (sopos_indices target (SND row)))
End

Theorem sot_lift_exact:
  sot_lift source target i k = SOME j <=>
  i < LENGTH source /\ j < LENGTH target /\
  SND (EL j target) = SND (EL i source) /\
  k = LENGTH (FILTER (λr. SND r = SND (EL i source)) (TAKE j target))
Proof
  simp[sot_lift_def,OPTION_BIND_SOME,oEL_EQ_EL,sopos_indices_ordinal] >>
  metis_tac[sopos_indices_ordinal,oEL_EQ_EL]
QED

Theorem sot_lift_some:
  IS_SOME (sot_lift a b i k) <=>
  i < LENGTH a /\ k < LENGTH (FILTER (λr. SND r = SND (EL i a)) b)
Proof
  Cases_on `i < LENGTH a` >>
  Cases_on `k < LENGTH (FILTER (λr. SND r = SND (EL i a)) b)` >>
  simp[sot_lift_def,oEL_THM,sopos_indices_length]
QED

Theorem sot_lift_relation:
  (?k. sot_lift a b i k = SOME j) <=>
  i < LENGTH a /\ j < LENGTH b /\ SND (EL j b) = SND (EL i a)
Proof simp[sot_lift_exact] >> metis_tac[]
QED

Theorem sot_pull_back:
  sot_lift a b i k = SOME j ==>
  sot_lift b a j (LENGTH (FILTER (λr. SND r = SND (EL j b)) (TAKE i a))) = SOME i
Proof simp[sot_lift_exact] >> metis_tac[]
QED

(* A reader which obtains a target ordinal and then queries its alternative
   receives that actual target candidate. The original ordinal and input
   remain part of the historical observation, even when candidates differ. *)
Theorem sot_selected_readers:
  soi_table f xs = SOME a /\ soi_table g ys = SOME b /\ sot_lift a b i k = SOME j ==>
  i < LENGTH xs /\ j < LENGTH ys /\
  oEL j (MAP FST b) = SOME (EL j ys) /\
  ?v. f i (EL i xs) = SOME v /\ g j (EL j ys) = SOME v
Proof simp[soi_table_at,sot_lift_exact,oEL_EQ_EL,EL_MAP] >> metis_tac[EL_MAP]
QED

Definition sot_through_def:
  sot_through a b c i h k =
    OPTION_BIND (sot_lift a b i h) (λj. sot_lift b c j k)
End

(* The second choice k counts occurrences in the final table. Every
   successful middle choice gives the same final ordinal as a direct lift. *)
Theorem sot_same_suffix:
  sot_lift a b i h = SOME j ==> sot_lift b c j k = sot_lift a c i k
Proof
  simp[sot_lift_exact] >> strip_tac >> simp[sot_lift_def,oEL_THM]
QED

Theorem sot_through_choice:
  sot_through a b c i h k =
    if IS_SOME (sot_lift a b i h) then sot_lift a c i k else NONE
Proof
  Cases_on `sot_lift a b i h` >> simp[sot_through_def] >> metis_tac[sot_same_suffix]
QED

Theorem sot_through_agrees:
  (sot_through a b c i h k = sot_lift a c i k) <=>
  sot_lift a c i k = NONE \/
    (i < LENGTH a /\ h < LENGTH (FILTER (λr. SND r = SND (EL i a)) b))
Proof
  simp[sot_through_choice,GSYM sot_lift_some] >> Cases_on `sot_lift a b i h` >> simp[]
QED

Triviality sot_mem_at:
  MEM v (MAP SND rows) <=> ?i. i < LENGTH rows /\ SND (EL i rows) = v
Proof simp[MEM_EL] >> metis_tac[EL_MAP]
QED

Theorem sot_through_exists:
  (?h. sot_through a b c i h k = SOME j) <=>
  sot_lift a c i k = SOME j /\ MEM (SND (EL i a)) (MAP SND b)
Proof
  simp[sot_through_def,OPTION_BIND_SOME,sot_lift_exact,sot_mem_at] >> metis_tac[]
QED

(* The same direct and composite choices are available exactly when every
   reading reached at both endpoints has at least one middle occurrence. *)
Theorem sot_compose_exact:
  (!i k j. (?h. sot_through a b c i h k = SOME j) <=> sot_lift a c i k = SOME j) <=>
  set (MAP SND a) INTER set (MAP SND c) SUBSET set (MAP SND b)
Proof
  simp[sot_through_exists,sot_lift_exact,SUBSET_DEF,sot_mem_at] >> metis_tac[]
QED

Triviality sot_filter_nonempty:
  0 < LENGTH (FILTER (λr. SND r = v) rows) <=> MEM v (MAP SND rows)
Proof Induct_on `rows` >> simp[] >> gen_tac >> Cases_on `SND h = v` >> simp[] >> metis_tac[]
QED

(* Choose the first matching target occurrence. Unlike a bare existential
   this gives a deterministic implementable choice for every source ordinal. *)
Theorem sot_total_first:
  (!i. i < LENGTH a ==> IS_SOME (sot_lift a b i 0)) <=>
  set (MAP SND a) SUBSET set (MAP SND b)
Proof simp[sot_lift_some,sot_filter_nonempty,SUBSET_DEF,sot_mem_at] >> metis_tac[]
QED

Theorem sot_total_map:
  (?section. !i. i < LENGTH a ==> sot_lift a b i 0 = SOME (section i)) <=>
  set (MAP SND a) SUBSET set (MAP SND b)
Proof
  rewrite_tac[GSYM sot_total_first] >> eq_tac >> strip_tac
  >- (rpt strip_tac >> simp[IS_SOME_EXISTS] >> metis_tac[]) >>
  qexists_tac `λi. THE (sot_lift a b i 0)` >> rpt strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
  Cases_on `sot_lift a b i 0` >> simp[]
QED
