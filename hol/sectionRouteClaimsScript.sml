Theory sectionRouteClaims
Ancestors sectionRouteRepair sectionRouteLookup commonWitness commonWitnessInterpretation
          list pair option arithmetic

(* An offer is (physical ordinal, full token/row). A Candle witness is its
   *rank in the ordered basis fiber*, the input accepted by reroute. *)
Definition src_cohort_def:
  src_cohort oldBasis key saved = FILTER (λold. oldBasis old = key) saved
End
Definition src_ranks_def:
  src_ranks accept old offers =
    FILTER (λw. accept old (EL w offers)) (GENLIST I (LENGTH offers))
End
Definition src_rows_def:
  src_rows name accept cohort offers = MAP (λold. (name old,src_ranks accept old offers)) cohort
End

Theorem src_rank_exact:
  MEM w (src_ranks accept old offers) <=> w < LENGTH offers /\ accept old (EL w offers)
Proof simp[src_ranks_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED

Theorem src_distinct_rows:
  MAP FST (src_rows name accept cohort offers) = MAP name cohort /\
  EVERY (λrow. ALL_DISTINCT (SND row)) (src_rows name accept cohort offers)
Proof
  Induct_on ‘cohort’ >> fs[src_rows_def,src_ranks_def,FILTER_ALL_DISTINCT,ALL_DISTINCT_GENLIST]
QED

Theorem src_common_exact:
  cohort <> [] ==>
  (common_value (src_rows name accept cohort offers) w <=>
    ?r. oEL w offers = SOME r /\ EVERY (λold. accept old r) cohort)
Proof
  Cases_on ‘cohort’ >> simp[common_value_exact,src_rows_def,MEM_MAP,oEL_EQ_EL,EVERY_MEM] >>
  metis_tac[src_rank_exact,PAIR_EQ]
QED

Triviality src_rows_empty[simp]:
  src_rows name accept cohort offers = [] <=> cohort = []
Proof simp[src_rows_def]
QED

Theorem src_decision:
  common_decision here stamp (src_rows name accept cohort offers) w = 0 <=>
  here = stamp /\ cohort <> [] /\
  ?r. oEL w offers = SOME r /\ EVERY (λold. accept old r) cohort
Proof
  Cases_on ‘here = stamp’ >> Cases_on ‘cohort = []’ >>
  simp[common_decision_def,src_common_exact] >> rw[]
QED

Theorem src_candle_intersection:
  cohort <> [] ==>
  (cwi_sequent I view caseName (src_rows name accept cohort offers) w <=>
    ?r. oEL w offers = SOME r /\ EVERY (λold. accept old r) cohort)
Proof
  strip_tac >> simp[cwi_membership] >> metis_tac[src_common_exact,common_value_exact]
QED

Theorem src_basis_policy_iff:
  MEM key (MAP oldBasis saved) ==>
  ((?w. common_decision here here
            (src_rows name accept (src_cohort oldBasis key saved)
              (srl_choices newBasis key 0 current)) w = 0) <=>
   EXISTS (srh_fits oldBasis accept saved key) (srl_choices newBasis key 0 current))
Proof
  simp[src_decision,src_cohort_def,EXISTS_MEM,srh_fits_def,EVERY_MEM,MEM_FILTER,
       FILTER_EQ_NIL,oEL_EQ_EL,MEM_MAP] >> metis_tac[MEM_EL]
QED

(* Old guards may suspend. A completion answers unopened cells arbitrarily
   while respecting all surveyed verdicts. Positive and negative certificates
   therefore have different evidentiary requirements. *)
Definition src_extends_def:
  src_extends survey complete <=>
   !old r b. survey old r = SOME b ==> (complete old r <=> b)
End
Definition src_possible_def:
  src_possible cohort offers complete <=>
    EXISTS (λr. EVERY (λold. complete old r) cohort) offers
End

Triviality src_extends_bounds:
  src_extends survey (λold r. survey old r = SOME T) /\
  src_extends survey (λold r. survey old r <> SOME F)
Proof simp[src_extends_def] >> metis_tac[]
QED

Theorem src_fixed_acceptance:
  (!complete. src_extends survey complete ==> src_possible cohort offers complete) <=>
  ?r. MEM r offers /\ !old. MEM old cohort ==> survey old r = SOME T
Proof
  simp[src_possible_def,EXISTS_MEM,EVERY_MEM] >> eq_tac
  >- (strip_tac >>
      first_x_assum (qspec_then ‘λold r. survey old r = SOME T’ mp_tac) >>
      simp[src_extends_bounds]) >>
  simp[src_extends_def] >> metis_tac[]
QED

Theorem src_exhaustive_obstruction:
  (!complete. src_extends survey complete ==> ~src_possible cohort offers complete) <=>
  !r. MEM r offers ==> ?old. MEM old cohort /\ survey old r = SOME F
Proof
  simp[src_possible_def,EXISTS_MEM,EVERY_MEM] >> eq_tac
  >- (strip_tac >>
      first_x_assum (qspec_then ‘λold r. survey old r <> SOME F’ mp_tac) >>
      simp[src_extends_bounds] >> metis_tac[]) >>
  simp[src_extends_def] >> metis_tac[]
QED

Theorem src_pending_outcomes:
  ~(?r. MEM r offers /\ !old. MEM old cohort ==> survey old r = SOME T) /\
  ~(!r. MEM r offers ==> ?old. MEM old cohort /\ survey old r = SOME F) ==>
  (?lo. src_extends survey lo /\ ~src_possible cohort offers lo) /\
  (?hi. src_extends survey hi /\ src_possible cohort offers hi)
Proof metis_tac[src_fixed_acceptance,src_exhaustive_obstruction]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteClaims");
