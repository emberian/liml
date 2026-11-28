Theory scopedObserverExecution
Ancestors scopedObserverPolicy scopedObserverRanking scopedObserverOffer
          scopedInteractionGate scopedOperationExecution scopedOperationProgram
          scopedReplyFamily numpair list option pair arithmetic

Definition soe_candidate_def:
  soe_candidate (p,i,s,g) =
    <| sor_priority := p; sor_index := i; sor_site := s; sor_ground := g |>
End

Definition soe_rank_sites_def:
  soe_rank_sites eval policy row journal slots missing =
    OPTION_MAP (sor_rank o MAP soe_candidate)
      (sop_candidates eval policy row journal slots missing)
End

(* Every site sees the original chronological bank. so_terms is the source
   semantics and soe_terms evaluates each scalar with vat opcode 8. The
   equality includes an unavailable field, wrong result, and an empty rank. *)
Theorem soe_grade_native:
  EVERY (\r. LENGTH r = 8) rows ==>
  sop_grade soe_terms policy cells rows = sop_grade so_terms policy cells rows
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`policy`,`cells`,`rows`,`[]`] soe_program_exact) >>
  simp[so_run_def,sop_grade_def]
QED

Theorem soe_rank_sites_native:
  LENGTH row = 8 /\ EVERY (\r. LENGTH r=8) journal ==>
  soe_rank_sites soe_terms policy row journal slots missing =
  soe_rank_sites so_terms policy row journal slots missing
Proof
  strip_tac >>
  `sop_score soe_terms policy row journal slots missing =
   sop_score so_terms policy row journal slots missing`
    by simp[FUN_EQ_THM,sop_score_def,soe_grade_native,LET_THM] >>
  simp[soe_rank_sites_def,sop_candidates_def]
QED

Triviality soe_member:
  MEM x (MAP soe_candidate raw) <=>
    MEM (x.sor_priority,x.sor_index,x.sor_site,x.sor_ground) raw
Proof
  simp[MEM_MAP] >> eq_tac >> strip_tac
  >- (PairCases_on `y` >> gvs[soe_candidate_def]) >>
  qexists_tac `(x.sor_priority,x.sor_index,x.sor_site,x.sor_ground)` >>
  simp[soe_candidate_def,sor_candidate_component_equality]
QED

(* The precise eligibility judgment includes the unfiltered ordinal and
   distinct missing count. A policy can inspect the actual return or any
   row in this very journal through ordinary operation-program evidence. *)
Definition soe_eligible_def:
  soe_eligible policy row journal slots missing x <=>
    x.sor_index < LENGTH slots /\ EL x.sor_index slots = (x.sor_site,x.sor_ground) /\
    MEM x.sor_ground missing /\
    so_run (sop_coords (LENGTH slots) (LENGTH (nub missing)) row x.sor_index
              (x.sor_site,x.sor_ground)) (row::journal) [] policy =
      SOValue (SOPair SOBool SONat) (npair 1 x.sor_priority)
End

Theorem soe_eligible_mem:
  sop_candidates so_terms policy row journal slots missing = SOME raw ==>
   (MEM x (MAP soe_candidate raw) <=> soe_eligible policy row journal slots missing x)
Proof rw[soe_member,soe_eligible_def,so_run_def] >> metis_tac[sop_candidates_exact]
QED
