Theory scopedObserverReadout
Ancestors scopedObserverExecution scopedObserverPolicy scopedObserverRanking scopedObserverOffer scopedInteractionGate scopedOperationExecution scopedOperationProgram scopedReplyFamily list option pair arithmetic

(* Reading the shape result separately avoids rewriting the addressed row
   by its own reconstruction when transporting the evaluation judgment. *)
Triviality soe_wait_shape:
  sf_gate facts ed q row journal = SFWait slots missing ==>
  LENGTH row = 8 /\ EVERY (\r. LENGTH r=8) journal
Proof metis_tac[soo_wait]
QED

Theorem soe_ranked_pool:
  sf_gate facts ed q row journal = SFWait slots missing /\
  soe_rank_sites soe_terms policy row journal slots missing = SOME ranked ==>
  ?pool. ranked = sor_rank pool /\
         !x. MEM x pool <=> soe_eligible policy row journal slots missing x
Proof
  strip_tac >> drule soe_wait_shape >> strip_tac >>
  qpat_x_assum `soe_rank_sites _ _ _ _ _ _ = _` mp_tac >>
  simp[soe_rank_sites_native,soe_rank_sites_def,OPTION_MAP_EQ_SOME] >>
  disch_then (qx_choose_then `raw` strip_assume_tac) >>
  qexists_tac `MAP soe_candidate raw` >> simp[] >>
  gen_tac >> irule soe_eligible_mem >> simp[]
QED

Triviality soe_gate_request:
  sf_gate facts ed q row journal = SFWait slots missing /\
  soe_eligible policy row journal slots missing x ==>
  sig_select ed (SFWait slots missing) catalog (SIGRequest x.sor_site) =
     SOME (SIGAsk x.sor_site x.sor_ground)
Proof
  strip_tac >> drule soo_request_exact >> disch_then (fn th => rewrite_tac[th]) >>
  fs[soe_eligible_def] >> metis_tac[EL_MEM]
QED

Triviality soe_ground_coverage:
  MEM g (MAP (\c. c.sor_ground) (sor_rank pool)) <=>
  ?c. MEM c pool /\ c.sor_ground = g
Proof simp[sor_rank_coverage,MEM_MAP] >> metis_tac[]
QED

Theorem soe_offer_ranking:
  sf_gate facts ed q row journal = SFWait slots missing /\
  soe_rank_sites soe_terms policy row journal slots missing = SOME ranked ==>
  ALL_DISTINCT (MAP (\x. x.sor_ground) ranked) /\
  (!g. MEM g (MAP (\x. x.sor_ground) ranked) <=>
       ?x. soe_eligible policy row journal slots missing x /\ x.sor_ground = g) /\
  (!x. MEM x ranked ==> soe_eligible policy row journal slots missing x /\
       sig_select ed (SFWait slots missing) catalog (SIGRequest x.sor_site) =
         SOME (SIGAsk x.sor_site x.sor_ground) /\
       !y. soe_eligible policy row journal slots missing y /\ y.sor_ground = x.sor_ground ==>
          sor_le x y) /\
  (!first rest. ranked = first::rest ==>
       !y. soe_eligible policy row journal slots missing y ==> sor_le first y)
Proof
  strip_tac >> drule_all soe_ranked_pool >>
  disch_then (qx_choose_then `pool` strip_assume_tac) >>
  qpat_x_assum `ranked = _` SUBST_ALL_TAC >>
  rpt conj_tac
  >- simp[sor_rank_distinct]
  >- (gen_tac >> rewrite_tac[soe_ground_coverage] >> metis_tac[])
  >- (gen_tac >> strip_tac >>
      `MEM x pool` by metis_tac[sor_rank_member] >>
      rpt conj_tac
      >- metis_tac[]
      >- metis_tac[soe_gate_request]
      >> metis_tac[sor_rank_optimal]) >>
  metis_tac[sor_rank_head_minimum]
QED
