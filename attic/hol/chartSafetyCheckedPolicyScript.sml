Theory chartSafetyCheckedPolicy
Ancestors chartSafetyWinning chartSafetyPolicyDomain chartSafetyPolicyLookup
  chartSafetyCanonicalRegion chartSafetyCertificate chartSafetyCheckedMove
  chartSafetyCheckedLink chartSafetyGame chartSafetyArena chartSafetySynthesis
  chartSafetyRegion chartSafetyFixpoint chartSafetyRank list rich_list pair option alist

(* The local certificate checker accepts the complete table and loss ranks
   produced by synthesis, including empty regions and empty policy tables. *)
Theorem cgp_solution_verifies:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    cgc_verify states charts winning rows ranks
Proof
  strip_tac >>
  `cg_wellformed states charts` by metis_tac[cg_solution_exact] >>
  `cgb_closed states charts winning (ALOOKUP rows)` by metis_tac[cgw_checked_policy] >>
  `!s a. ALOOKUP rows s = SOME a ==> MEM s winning /\ cg_kind (EL s states) = 3` by
    (rpt strip_tac >> metis_tac[cgl_exact_domain,IS_SOME_DEF]) >>
  `cgc_region (cg_reduce states charts) winning ranks` by
    (drule (iffLR cg_solution_exact) >> strip_tac >>
     metis_tac[cgr_region,cg_reduce_length]) >>
  `EVERY (cgc_link rows) (FLAT charts)` by metis_tac[cgc_closed_links] >>
  `!s. s < LENGTH states ==>
    cgc_move winning rows s (cg_nth CSLoss (cg_reduce states charts) s)` by
     (rpt strip_tac >>
      `cg_nth CSLoss (cg_reduce states charts) s = cg_reduce_at states charts s` by
        metis_tac[cg_nth_el,cg_reduce_length,cg_reduce_el] >>
      asm_rewrite_tac[] >> irule cgm_verify_move >> metis_tac[]) >>
  drule cgl_key_bounds >> strip_tac >>
  simp[cgc_verify_def,EVERY_MEM,MEM_COUNT_LIST] >> fs[EVERY_MEM]
QED

Theorem cgp_synthesis_verifies:
  cgk_solve states charts = SOME (winning,rows,ranks) ==>
    cgc_verify states charts winning rows ranks
Proof metis_tac[cgk_solve_exact,cgp_solution_verifies]
QED
