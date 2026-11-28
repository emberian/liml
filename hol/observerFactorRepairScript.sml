Theory observerFactorRepair
Ancestors observerFactor observerRefoliation pred_set pair

(* A policy extension grants specific, previously missing second-leg
   edges. It does not change the direct or first-leg policy. *)
Definition ofr_extend_def:
  ofr_extend bc edges j k <=> bc j k \/ (j,k) IN edges
End

Definition ofr_additions_def:
  ofr_additions direct edges j = {k | k IN direct /\ (j,k) IN edges}
End

Definition ofr_edges_def:
  ofr_edges j positions = IMAGE (λk. (j,k)) positions
End

Theorem ofr_cover_change:
  j IN ofc_middle a b ab i ==>
  ofc_cover a b c ab (ofr_extend bc edges) ac i j =
  ofc_cover a b c ab bc ac i j UNION ofr_additions (ofc_direct a c ac i) edges j
Proof
  simp[EXTENSION,ofc_factor_witness,ofc_middle_def,ofc_direct_def,
       ofr_extend_def,ofr_additions_def] >> metis_tac[]
QED

(* Requests are positions. Pinning j determines the unique least set
   of extra standing edges that covers this open consumer's interface. *)
Theorem ofr_contract_repair:
  j IN ofc_middle a b ab i /\ wants SUBSET ofc_direct a c ac i ==>
  (wants SUBSET ofc_cover a b c ab (ofr_extend bc edges) ac i j <=>
   ofr_edges j (wants DIFF ofc_cover a b c ab bc ac i j) SUBSET edges)
Proof
  strip_tac >> simp[ofr_cover_change,ofr_edges_def,ofr_additions_def,
                    IMAGE_SUBSET,SUBSET_DEF] >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem ofr_early_repair:
  j IN ofc_early a b c ab (ofr_extend bc edges) ac i <=>
  j IN ofc_middle a b ab i /\
  ofr_edges j (ofc_direct a c ac i DIFF ofc_cover a b c ab bc ac i j) SUBSET edges
Proof
  simp[ofc_early_def] >> Cases_on `j IN ofc_middle a b ab i` >> simp[] >>
  `ofc_cover a b c ab (ofr_extend bc edges) ac i j SUBSET ofc_direct a c ac i`
      by simp[SUBSET_DEF,ofc_factor_witness] >>
  metis_tac[ofr_contract_repair,SUBSET_REFL,SUBSET_ANTISYM]
QED

(* A client that reads only see k permits substitution by another
   authorized endpoint. Each previously unachievable reading needs
   some presently granted representative. *)
Theorem ofr_readout_repair:
  j IN ofc_observers see a b c ab (ofr_extend bc edges) ac i <=>
  j IN ofc_middle a b ab i /\
  (IMAGE see (ofc_direct a c ac i) DIFF IMAGE see (ofc_cover a b c ab bc ac i j))
      SUBSET IMAGE see (ofr_additions (ofc_direct a c ac i) edges j)
Proof
  simp[ofc_observers_def] >> Cases_on `j IN ofc_middle a b ab i` >>
  simp[ofr_cover_change,IMAGE_UNION] >>
  `IMAGE see (ofc_cover a b c ab bc ac i j) SUBSET IMAGE see (ofc_direct a c ac i)`
      by (irule IMAGE_SUBSET >> simp[SUBSET_DEF,ofc_factor_witness]) >>
  `IMAGE see (ofr_additions (ofc_direct a c ac i) edges j) SUBSET IMAGE see (ofc_direct a c ac i)`
      by (irule IMAGE_SUBSET >> simp[SUBSET_DEF,ofr_additions_def]) >>
  fs[SUBSET_DEF,EXTENSION] >> metis_tac[]
QED

Theorem ofr_edges_disjoint:
  j <> h ==> DISJOINT (ofr_edges j ks) (ofr_edges h ls)
Proof simp[ofr_edges_def,DISJOINT_ALT,IN_IMAGE] >> metis_tac[PAIR_EQ]
QED

Theorem ofr_exact_edge_representatives:
  selected SUBSET direct ==>
  ofr_additions direct (ofr_edges j selected) j = selected
Proof simp[ofr_additions_def,ofr_edges_def,EXTENSION,IN_IMAGE,SUBSET_DEF] >> metis_tac[]
QED
