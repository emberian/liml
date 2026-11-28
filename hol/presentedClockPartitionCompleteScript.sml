Theory presentedClockPartitionComplete
Ancestors
  presentedClockPartition presentedClockDeductions presentedClockComponents
  presentedClockObservation While list pair option arithmetic

(* A compact replay may share earlier deductions. To compose certificates
   it suffices to know what every reading constant on their edges observes.
   This also lets both directions of a supplied edge serve a checked path. *)
Definition pcc_entails_def:
  pcc_entails edges x y <=>
    !colour:num->num. (!a b. MEM (a,b) edges ==> colour a = colour b) ==>
                      colour x = colour y
End

Triviality pcc_splice:
  (MEM (x,z) first \/ MEM (z,x) first) /\ pcc_entails rest z y ==>
  pcc_entails (first ++ rest) x y
Proof simp[pcc_entails_def] >> metis_tac[]
QED

Triviality pcc_chain_certificate:
  !cs x y done. pco_check ps ns f g rs x cs = SOME y ==>
  ?cert extra. pcp_edges ps ns f g rs done cert = SOME (done ++ extra) /\
               pcc_entails extra x y
Proof
  Induct
  >- (rw[pco_check_def] >> qexistsl_tac [`[]`,`[]`] >>
      simp[pcp_edges_def,pcc_entails_def]) >>
  rpt gen_tac >> simp[pco_cons] >> strip_tac >>
  drule_then (qspec_then `done` strip_assume_tac) pcp_replay_cell >>
  first_x_assum (qspecl_then [`z`,`y`,`done ++ extra`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`cert ++ cert'`,`extra ++ extra'`] >>
  simp[pcp_edges_append,APPEND_ASSOC] >> metis_tac[pcc_splice]
QED

Triviality pcc_entails_append:
  (pcc_entails a x y \/ pcc_entails b x y) ==> pcc_entails (a ++ b) x y
Proof simp[pcc_entails_def] >> metis_tac[]
QED

(* Only one chain per point is needed: its endpoint is the proposed
   representative. Row references remain chronological across chains. *)
Theorem pcc_collect:
  !xs done. (!x. MEM x xs ==> pco_related ps ns f g rs x (rep x)) ==>
  ?cert extra. pcp_edges ps ns f g rs done cert = SOME (done ++ extra) /\
               !x. MEM x xs ==> pcc_entails extra x (rep x)
Proof
  Induct
  >- (rw[] >> qexistsl_tac [`[]`,`[]`] >> simp[pcp_edges_def]) >>
  rpt gen_tac >> strip_tac >>
  `?cs. pco_check ps ns f g rs h cs = SOME (rep h)`
    by (fs[pco_related_def] >> metis_tac[]) >>
  `?cert extra. pcp_edges ps ns f g rs done cert = SOME (done ++ extra) /\
     pcc_entails extra h (rep h)` by metis_tac[pcc_chain_certificate] >>
  first_x_assum (qspec_then `done ++ extra` mp_tac) >>
  impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  qexistsl_tac [`cert ++ cert'`,`extra ++ extra'`] >>
  simp[pcp_edges_append,APPEND_ASSOC] >> metis_tac[pcc_entails_append]
QED

Triviality pcc_components_entail:
  EVERY (λ(a,b). a < n /\ b < n) edges /\ pcc_entails edges x y ==>
  EL x (pcp_components n edges) = EL y (pcp_components n edges)
Proof
  simp[EVERY_MEM,pcc_entails_def] >> strip_tac >>
  first_x_assum (qspec_then `λi. EL i (pcp_components n edges)` mp_tac) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> metis_tac[pcp_components_edge]
QED

(* Completeness is existential: one can duplicate a shared antecedent when
   collecting independent paths. A supplied certificate that already shares
   its deductions is accepted by the same checker. *)
Theorem pcp_partition_complete:
  pco_wf (GENLIST I n) ns f g rs /\ pcp_canonical reps /\ LENGTH reps = n /\
  (!x y. x < n /\ y < n ==> (EL x reps = EL y reps <=>
    pco_related (GENLIST I n) ns f g rs x y)) ==>
  ?reasons edges. pcp_check n ns f g rs reps reasons edges
Proof
  strip_tac >>
  `!x. MEM x (GENLIST I n) <=> x < n` by simp[MEM_GENLIST] >>
  `!x. MEM x (GENLIST I n) ==> pco_related (GENLIST I n) ns f g rs x (EL x reps)` by
    (rpt strip_tac >>
     `EL x reps <= x /\ EL (EL x reps) reps = EL x reps`
       by metis_tac[pcp_canonical_def] >>
     `EL x reps < n` by (res_tac >> decide_tac) >> metis_tac[]) >>
  mp_tac (Q.SPECL [`(GENLIST I n)`,`[]`]
    (Q.INST [`ps` |-> `(GENLIST I n)`,`rep` |-> `λx. EL x reps`] pcc_collect)) >>
  simp[] >> strip_tac >>
  `EVERY (λ(a,b). a < n /\ b < n) extra` by
    (drule_all pcp_edges_domain >> simp[EVERY_MEM,FORALL_PROD]) >>
  `!x. x < n ==> EL x (pcp_components n extra) =
                  EL (EL x reps) (pcp_components n extra)`
    by metis_tac[pcc_components_entail] >>
  `pcp_prepared n ns f g rs (pcp_components n extra) cert extra`
    by simp[pcp_prepared_def] >>
  `!x. x < n ==> pco_related (GENLIST I n) ns f g rs x (EL x (pcp_components n extra))`
    by metis_tac[pcp_prepared_sound] >>
  `reps = pcp_components n extra` by
    (irule pcp_canonical_unique >> simp[pcp_components_labels] >>
     metis_tac[pco_equivalence]) >>
  qexistsl_tac [`cert`,`extra`] >>
  simp[pcp_check_characterization,pcp_prepared_def]
QED

Theorem pcp_certifiable_partitions:
  pco_wf (GENLIST I n) ns f g rs ==>
  ((?reasons edges. pcp_check n ns f g rs reps reasons edges) <=>
   pcp_canonical reps /\ LENGTH reps = n /\
   !x y. x < n /\ y < n ==> (EL x reps = EL y reps <=>
     pco_related (GENLIST I n) ns f g rs x y))
Proof
  strip_tac >> reverse eq_tac >- metis_tac[pcp_partition_complete] >>
  strip_tac >> gvs[pcp_check_characterization] >>
  drule pcp_prepared_shape >> simp[pcp_canonical_def,pco_equivalence]
QED

(* Every finite well-formed presentation has such a vector. The least
   operator here specifies the mathematical target of the finite checker. *)
Definition pcc_rep_def:
  pcc_rep ps ns f g rs x = $LEAST (pco_related ps ns f g rs x)
End

Triviality pcc_rep_member:
  pco_related ps ns f g rs x (pcc_rep ps ns f g rs x) /\
  pcc_rep ps ns f g rs x <= x
Proof
  simp[pcc_rep_def] >>
  mp_tac (Q.INST [`P` |-> `pco_related ps ns f g rs x`] FULL_LEAST_INTRO |>
          Q.SPEC `x`) >> simp[pco_equivalence]
QED

Triviality pcc_rep_equal:
  pcc_rep ps ns f g rs x = pcc_rep ps ns f g rs y <=> pco_related ps ns f g rs x y
Proof
  eq_tac
  >- metis_tac[pcc_rep_member,pco_equivalence] >>
  simp[GSYM pco_class_eq,pcc_rep_def]
QED

Theorem pcp_presentation_certifiable:
  pco_wf (GENLIST I n) ns f g rs ==>
  ?reasons edges.
    pcp_check n ns f g rs (GENLIST (pcc_rep (GENLIST I n) ns f g rs) n) reasons edges
Proof
  strip_tac >> irule pcp_partition_complete >>
  simp[EL_GENLIST,pcc_rep_equal,pcp_canonical_def] >>
  rpt strip_tac >>
  `pcc_rep (GENLIST I n) ns f g rs x <= x` by simp[pcc_rep_member] >>
  `pcc_rep (GENLIST I n) ns f g rs x < n` by decide_tac >>
  simp[EL_GENLIST,pcc_rep_member,pcc_rep_equal] >> metis_tac[pcc_rep_member,pco_equivalence]
QED
