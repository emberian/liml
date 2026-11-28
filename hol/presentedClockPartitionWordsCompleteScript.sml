Theory presentedClockPartitionWordsComplete
Ancestors presentedClockPartitionWords presentedClockPartitionComplete presentedClockSpanning
  presentedClockPartitionRows presentedClockPermutation presentedClockComponents
  presentedClockDeductions presentedClockPartition presentedClockObservation list pair arithmetic

(* A malformed roster or signed equation has no certificate. For a valid
   presentation exactly its array of least representatives is certifiable. *)
Theorem pcp_words_partition_complete:
  (?rows. pcp_words_check n tables pairs reps rows) <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  pcp_canonical reps /\ LENGTH reps = n /\
  !x y. x < n /\ y < n ==> (EL x reps = EL y reps <=>
    pco_related (GENLIST I n) (GENLIST I (LENGTH tables))
      (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs) x y)
Proof
  rewrite_tac[pcp_words_certifiable] >> metis_tac[pcp_certifiable_partitions,pcw_wellformed]
QED

Theorem pcp_words_certificate_exists:
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs ==>
  ?rows. pcp_words_check n tables pairs
    (GENLIST (pcc_rep (GENLIST I n) (GENLIST I (LENGTH tables))
      (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs)) n) rows
Proof
  simp[pcp_words_certifiable] >> metis_tac[pcp_presentation_certifiable,pcw_wellformed]
QED

Triviality pcw_edges_length:
  !reasons prev edges. pcp_edges ps ns f g rs prev reasons = SOME edges ==>
    LENGTH edges = LENGTH prev + LENGTH reasons
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs prev h` >> simp[] >> strip_tac >>
  first_x_assum drule >> simp[]
QED

(* Encoding uses one five-word row per deduction, including suffix rows
   that share an earlier edge. Byte transport therefore preserves any
   bound expressed on the number of checked reasons. *)
Theorem pcp_words_row_count:
  (?rows. pcp_words_check n tables pairs reps rows /\ LENGTH rows = k) <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  ?reasons edges. pcp_check n (GENLIST I (LENGTH tables)) (pcw_forward tables)
    (pcw_backward tables) (pcw_relations pairs) reps reasons edges /\
    LENGTH reasons = k
Proof
  rewrite_tac[pcp_words_validation,pcw_rows_exact] >> eq_tac >> strip_tac
  >- (gvs[] >> qexistsl_tac [`reasons`,`edges`] >> simp[]) >>
  `LENGTH reasons = LENGTH edges` by
    (fs[pcp_check_def,pcp_prepared_def] >> drule pcw_edges_length >> simp[]) >>
  qexists_tac `MAP pcw_put_row (ZIP (reasons,edges))` >> simp[] >>
  qexistsl_tac [`reasons`,`edges`] >> simp[]
QED

(* The lower bound counts even certificates that use redundant antecedents.
   A spanning set of deductions attains that bound in the physical format. *)
Theorem pcp_words_minimum:
  (?rows. pcp_words_check n tables pairs reps rows) ==>
  (?rows. pcp_words_check n tables pairs reps rows /\
          LENGTH rows = n - CARD (set reps)) /\
  (!rows. pcp_words_check n tables pairs reps rows ==>
          n - CARD (set reps) <= LENGTH rows)
Proof
  once_rewrite_tac[pcp_words_partition_complete] >> strip_tac >>
  conj_tac
  >- (simp[pcp_words_row_count] >>
      drule_all pcw_wellformed >> strip_tac >>
      drule_all pcf_exact_partition >> strip_tac >>
      qexistsl_tac [`reasons`,`edges`] >> simp[] >> decide_tac) >>
  gen_tac >> strip_tac >> drule (iffLR pcp_words_validation) >> strip_tac >>
  drule pcf_checked_lower_bound >> fs[pcw_rows_exact] >> decide_tac
QED
