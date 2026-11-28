Theory presentedClockSpanning
Ancestors
  presentedClockDeductions presentedClockComponents presentedClockForestRank
  presentedClockForestSaturation presentedClockPartitionClosure
  presentedClockPartition presentedClockObservation list pair option arithmetic

(* Every row is justified by the presentation and merges two components
   which were different immediately before that row. In particular all
   suffix references in a spanning forest name earlier productive rows. *)
Inductive pcf_forest:
  pcf_forest n ns f g rs [] [] /\
  (pcf_forest n ns f g rs cs es /\
   pcp_edge (GENLIST I n) ns f g rs es reason = SOME (a,b) /\
   EL a (pcp_components n es) <> EL b (pcp_components n es) ==>
   pcf_forest n ns f g rs (cs ++ [reason]) (es ++ [(a,b)]))
End

Theorem pcf_forest_replay:
  !cs es. pcf_forest n ns f g rs cs es ==>
    pcp_edges (GENLIST I n) ns f g rs [] cs = SOME es
Proof
  ho_match_mp_tac pcf_forest_ind >> simp[pcp_edges_append,pcp_edges_def]
QED

Triviality pcf_forest_edge_bounds:
  pco_wf (GENLIST I n) ns f g rs /\ pcf_forest n ns f g rs cs es /\
  pcp_edge (GENLIST I n) ns f g rs es reason = SOME (a,b) ==>
  a < n /\ b < n
Proof
  strip_tac >> drule pcf_forest_replay >> strip_tac >>
  `MEM a (GENLIST I n) /\ MEM b (GENLIST I n)` by
    metis_tac[pcp_edges_domain,pcp_edge_domain] >> gvs[]
QED

Theorem pcf_forest_size:
  !cs es. pcf_forest n ns f g rs cs es ==>
  pco_wf (GENLIST I n) ns f g rs ==>
  LENGTH cs + pcf_rank n es = n
Proof
  ho_match_mp_tac pcf_forest_strongind >> conj_tac >- simp[] >>
  rpt strip_tac >>
  `a < n /\ b < n` by metis_tac[pcf_forest_edge_bounds] >>
  `SUC (pcf_rank n (es ++ [(a,b)])) = pcf_rank n es` by metis_tac[pcf_rank_join] >>
  `LENGTH cs + pcf_rank n es = n` by metis_tac[] >> simp[] >> decide_tac
QED

(* If a closed forest has not yet been obtained, an admissible seed
   or one-letter suffix merges two more components. The class count
   strictly decreases, independently of which productive row is chosen. *)
Triviality pcf_saturate:
  !k cs es. pcf_rank n es = k /\ pcf_forest n ns f g rs cs es /\
    pco_wf (GENLIST I n) ns f g rs ==>
    ?reasons edges. pcf_forest n ns f g rs reasons edges /\
                    pcf_stuck n ns f g rs edges
Proof
  completeInduct_on `k` >> rpt strip_tac >>
  Cases_on `pcf_stuck n ns f g rs es` >- metis_tac[] >>
  fs[pcf_stuck_def] >>
  `a < n /\ b < n` by metis_tac[pcf_forest_edge_bounds] >>
  `pcf_rank n (es ++ [(a,b)]) < pcf_rank n es`
    by (`SUC (pcf_rank n (es ++ [(a,b)])) = pcf_rank n es`
      by metis_tac[pcf_rank_join] >> decide_tac) >>
  metis_tac[pcf_forest_rules]
QED

Theorem pcf_saturated_check:
  pco_wf (GENLIST I n) ns f g rs /\ pcf_forest n ns f g rs reasons edges /\
  pcf_stuck n ns f g rs edges ==>
  pcp_check n ns f g rs (pcp_components n edges) reasons edges
Proof
  strip_tac >>
  `pcp_prepared n ns f g rs (pcp_components n edges) reasons edges` by
    (drule pcf_forest_replay >> strip_tac >>
     drule_all pcp_edges_domain >> simp[pcp_prepared_def]) >>
  simp[pcp_check_characterization] >> rpt strip_tac >> eq_tac
  >- metis_tac[pcp_prepared_sound,pco_equivalence] >>
  strip_tac >> drule_all pcf_stuck_closed >> strip_tac >>
  drule_all pcp_closed_upper >> simp[]
QED

Theorem pcf_spanning_certificate:
  pco_wf (GENLIST I n) ns f g rs ==>
  ?reasons edges.
    pcf_forest n ns f g rs reasons edges /\
    pcp_check n ns f g rs (pcp_components n edges) reasons edges /\
    LENGTH reasons + pcf_rank n edges = n /\
    LENGTH reasons <= n - 1
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`n`,`[]`,`[]`] pcf_saturate) >>
  simp[pcf_forest_rules] >> strip_tac >>
  qexistsl_tac [`reasons`,`edges`] >>
  `LENGTH reasons + pcf_rank n edges = n` by metis_tac[pcf_forest_size] >>
  simp[] >> conj_tac >- metis_tac[pcf_saturated_check] >>
  Cases_on `n = 0` >> gvs[] >>
  `0 < pcf_rank n edges` by simp[pcf_rank_positive] >> decide_tac
QED

(* Thus the exact canonical vector has a certificate with one stored
   deduction for each occurrence beyond its class representative. *)
Theorem pcf_exact_partition:
  pco_wf (GENLIST I n) ns f g rs /\ pcp_canonical reps /\ LENGTH reps = n /\
  (!x y. x < n /\ y < n ==> (EL x reps = EL y reps <=>
    pco_related (GENLIST I n) ns f g rs x y)) ==>
  ?reasons edges. pcf_forest n ns f g rs reasons edges /\
    pcp_check n ns f g rs reps reasons edges /\
    LENGTH reasons + CARD (set reps) = n
Proof
  strip_tac >> drule_then strip_assume_tac pcf_spanning_certificate >>
  `reps = pcp_components n edges` by
    (irule pcp_canonical_unique >> simp[pcp_components_labels] >>
     metis_tac[pcp_check_characterization]) >>
  metis_tac[pcf_rank_def]
QED

Triviality pcf_replay_lower:
  !reasons es edges. pcp_edges ps ns f g rs es reasons = SOME edges ==>
    pcf_rank n es <= LENGTH reasons + pcf_rank n edges
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs es h` >> simp[] >>
  PairCases_on `x` >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac (Q.INST [`a` |-> `x0`,`b` |-> `x1`] pcf_rank_step_bound) >> decide_tac
QED

Theorem pcf_checked_lower_bound:
  pcp_check n ns f g rs reps reasons edges ==>
  n <= LENGTH reasons + CARD (set reps)
Proof
  rw[pcp_check_def,pcp_prepared_def,GSYM pcf_rank_def] >>
  drule pcf_replay_lower >> simp[]
QED
