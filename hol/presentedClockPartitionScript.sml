Theory presentedClockPartition
Ancestors
  presentedClockDeductions presentedClockComponents presentedClockPartitionClosure
  presentedClockObservation list pair option arithmetic

Definition pcp_label_def:
  pcp_label reps x = if x < LENGTH reps then EL x reps else x
End

(* Recompute all endpoints from their declared reasons. Merge their
   undirected components, starting each physical occurrence at its own
   index. The least index labels the merged component. *)
Definition pcp_prepared_def:
  pcp_prepared n ns f g rs reps reasons edges <=>
    pcp_edges (GENLIST I n) ns f g rs [] reasons = SOME edges /\
    EVERY (λ(a,b). a < n /\ b < n) edges /\
    reps = pcp_components n edges
End

Definition pcp_check_def:
  pcp_check n ns f g rs reps reasons edges <=>
    pcp_prepared n ns f g rs reps reasons edges /\
    pcp_closed n ns f g rs (pcp_label reps)
End

Theorem pcp_prepared_shape:
  pcp_prepared n ns f g rs reps reasons edges ==>
  LENGTH reps = n /\
  !x. x < n ==> EL x reps <= x /\ EL (EL x reps) reps = EL x reps
Proof simp[pcp_prepared_def,pcp_components_canonical] >>
  metis_tac[pcp_components_canonical]
QED

Theorem pcp_prepared_sound:
  pcp_prepared n ns f g rs reps reasons edges ==>
  !x. x < n ==> pco_related (GENLIST I n) ns f g rs x (EL x reps)
Proof
  simp[pcp_prepared_def] >> rpt strip_tac >> gvs[] >>
  irule pcp_components_sound >> simp[pco_equivalence] >>
  drule_at Any pcp_edges_sound >>
  simp[EVERY_MEM,FORALL_PROD] >> metis_tac[pco_equivalence]
QED

(* The DAG proves that each emitted class lies in the presented equality.
   Equation and letter closure prove the reverse inclusion. Together these
   exclude spurious merges and splits, even for an untrusted certificate. *)
Theorem pcp_check_characterization:
  pco_wf (GENLIST I n) ns f g rs ==>
  (pcp_check n ns f g rs reps reasons edges <=>
   pcp_prepared n ns f g rs reps reasons edges /\
   !x y. x < n /\ y < n ==>
     (EL x reps = EL y reps <=> pco_related (GENLIST I n) ns f g rs x y))
Proof
  strip_tac >> simp[pcp_check_def] >> eq_tac
  >- (strip_tac >> simp[] >> rpt gen_tac >> strip_tac >>
      drule pcp_prepared_shape >> strip_tac >>
      eq_tac
      >- (strip_tac >>
          `pco_related (GENLIST I n) ns f g rs x (EL x reps) /\
           pco_related (GENLIST I n) ns f g rs y (EL y reps)`
            by metis_tac[pcp_prepared_sound] >>
          metis_tac[pco_equivalence]) >>
      strip_tac >>
      `pcp_label reps x = pcp_label reps y` by metis_tac[pcp_closed_upper] >>
      gvs[pcp_label_def]) >>
  strip_tac >> simp[] >> irule pcp_closed_necessary >> simp[] >>
  drule pcp_prepared_shape >> strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[pcp_label_def]) >>
  gen_tac >> strip_tac >> `EL x reps <= x` by metis_tac[] >>
  `EL x reps < n` by decide_tac >> simp[pcp_label_def,pco_equivalence]
QED

Theorem pcp_checked_least:
  pcp_check n ns f g rs reps reasons edges /\ x < n ==>
  EL x reps < n /\ EL (EL x reps) reps = EL x reps /\
  (!y. y < n /\ EL x reps = EL y reps ==> EL x reps <= y)
Proof
  strip_tac >> fs[pcp_check_def] >> drule pcp_prepared_shape >> strip_tac >>
  `EL x reps <= x /\ EL (EL x reps) reps = EL x reps` by metis_tac[] >>
  `EL x reps < n` by decide_tac >> simp[] >> metis_tac[]
QED
