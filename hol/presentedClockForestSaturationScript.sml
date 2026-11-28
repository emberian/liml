Theory presentedClockForestSaturation
Ancestors presentedClockPartitionClosure presentedClockDeductions presentedClockComponents
          presentedClockObservation list pair arithmetic

Definition pcf_stuck_def:
  pcf_stuck n ns f g rs es <=>
    !reason a b. pcp_edge (GENLIST I n) ns f g rs es reason = SOME (a,b) ==>
      EL a (pcp_components n es) = EL b (pcp_components n es)
End

Triviality pcf_stuck_suffix:
  pcf_stuck n ns f g rs es /\ MEM (SND s) ns /\ MEM (a,b) es ==>
  EL (pco_letter f g s a) (pcp_components n es) =
  EL (pco_letter f g s b) (pcp_components n es)
Proof
  strip_tac >> `?i. i < LENGTH es /\ EL i es = (a,b)` by metis_tac[MEM_EL] >>
  fs[pcf_stuck_def] >> first_x_assum irule >> qexists_tac `PCPSuffix i s` >>
  simp[pcp_edge_def]
QED

Triviality pcf_move_to_component:
  (!a b. MEM (a,b) es ==> (read:num->num) a = read b) /\ x < n ==>
  read x = read (EL x (pcp_components n es))
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `λa b. (read:num->num) a = read b`] pcp_components_sound) >>
  simp[] >> disch_then (qspecl_then [`es`,`x`] mp_tac) >>
  simp[EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Triviality pcf_stuck_seed:
  pco_wf (GENLIST I n) ns f g rs /\ pcf_stuck n ns f g rs es /\
  MEM (u,v) rs /\ x < n ==>
  EL (pco_word f g u x) (pcp_components n es) =
  EL (pco_word f g v x) (pcp_components n es)
Proof
  strip_tac >> `?i. i < LENGTH rs /\ EL i rs = (u,v)` by metis_tac[MEM_EL] >>
  `pco_legal ns u /\ pco_legal ns v` by metis_tac[pco_wf_def] >>
  fs[pcf_stuck_def] >> first_x_assum irule >> qexists_tac `PCPSeed i x` >>
  simp[pcp_edge_def,pco_endpoints_def,pco_legal_def]
QED

(* Once no new seed or transported forest edge can join two components,
   every word equation holds, and every named letter acts on components. *)
Theorem pcf_stuck_closed:
  pco_wf (GENLIST I n) ns f g rs /\ pcf_stuck n ns f g rs es ==>
  pcp_closed n ns f g rs (λi. EL i (pcp_components n es))
Proof
  strip_tac >> simp[pcp_closed_spec] >> conj_tac
  >- (map_every qx_gen_tac [`s`,`x`] >> strip_tac >>
      mp_tac (Q.INST [`read` |-> `λi. EL (pco_letter f g s i) (pcp_components n es)`]
        pcf_move_to_component) >> simp[] >> metis_tac[pcf_stuck_suffix]) >>
  metis_tac[pcf_stuck_seed]
QED
