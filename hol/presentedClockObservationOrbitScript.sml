Theory presentedClockObservationOrbit
Ancestors presentedClockComparisonMemory presentedClockStreamGuards presentedClockStreaming
          presentedClockObservationSquares presentedClockObservationLaws presentedClockObservation
          presentedClockPermutation list pair

(* Kill each signed generator by an equation. Its least action
   congruence is the orbit partition of the original permutations. *)
Definition pso_orbit_def:
  pso_orbit ns chart x y <=> ?w. pco_legal ns w /\ pcr_eval chart w x = y
End
Definition pso_relations_def:
  pso_relations ns = FLAT (MAP (λg. [([(T,g)],[]);([(F,g)],[])]) ns)
End

Triviality pso_refl:
  pso_orbit ns chart x x
Proof simp[pso_orbit_def] >> qexists_tac `[]` >> simp[pco_legal_def,pcr_eval_def,pco_word_def]
QED
Triviality pso_append:
  pso_orbit ns chart x y /\ pco_legal ns v ==> pso_orbit ns chart x (pcr_eval chart v y)
Proof
  rw[pso_orbit_def] >> qexists_tac `w ++ v` >> fs[pco_legal_def,pcr_eval_def,pco_word_append]
QED
Triviality pso_word_invariant:
  pcr_chart ps ns chart /\ MEM y ps /\ pco_legal ns v ==>
  (pso_orbit ns chart x (pcr_eval chart v y) <=> pso_orbit ns chart x y)
Proof metis_tac[pso_append,pcr_cancel,pcs_inverse_legal]
QED

Theorem pso_related_in_orbit:
  pcr_chart ps ns chart /\ MEM x ps /\
  pco_related ps ns (FST chart) (SND chart) rs x y ==> pso_orbit ns chart x y
Proof
  strip_tac >>
  `pcl_obeys ps ns (FST chart) (SND chart) rs (pso_orbit ns chart x)`
    by (rw[pcl_obeys_def,pcl_head_def] >> pure_rewrite_tac[GSYM pcr_eval_def] >>
        `pco_legal ns (u ++ suffix) /\ pco_legal ns (v ++ suffix)` by fs[pco_legal_def] >>
        metis_tac[pso_word_invariant]) >>
  fs[pcl_constant] >> metis_tac[pso_refl]
QED

Triviality pso_single:
  MEM (SND s) ns ==> MEM ([s],[]) (pso_relations ns)
Proof
  Induct_on `ns` >> simp[pso_relations_def] >>
  Cases_on `s` >> Cases_on `q` >> fs[pso_relations_def] >> metis_tac[]
QED

Theorem pso_word_related:
  pcr_chart ps ns chart ==>
  !w x. MEM x ps /\ pco_legal ns w ==>
    pco_related ps ns (FST chart) (SND chart) (pso_relations ns) x (pcr_eval chart w x)
Proof
  strip_tac >> Induct >- simp[pcr_eval_def,pco_word_def,pco_equivalence] >> rpt strip_tac >>
  `MEM (SND h) ns /\ pco_legal ns [h] /\ pco_legal ns [] /\ pco_legal ns w` by fs[pco_legal_def] >>
  `MEM (pcr_eval chart [h] x) ps` by metis_tac[pcr_members] >>
  `pco_related ps ns (FST chart) (SND chart) (pso_relations ns)
     (pco_word (FST chart) (SND chart) [h] x) (pco_word (FST chart) (SND chart) [] x)`
    by metis_tac[pcl_relation,pso_single] >>
  fs[pcr_eval_def,pco_word_def] >> metis_tac[pco_equivalence]
QED

Theorem pso_partition_orbit:
  pcr_chart ps ns chart /\ MEM x ps ==>
  (pco_related ps ns (FST chart) (SND chart) (pso_relations ns) x y <=> pso_orbit ns chart x y)
Proof metis_tac[pso_related_in_orbit,pso_word_related,pso_orbit_def]
QED
