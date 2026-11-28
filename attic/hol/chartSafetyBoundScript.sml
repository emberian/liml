Theory chartSafetyBound
Ancestors chartSafetyFixpoint list rich_list arithmetic

(* A chain of n vertices ending in a loss removes one predecessor per round.
   This gives a lower bound for synchronous iteration over legal arenas, even
   when every environment transition has only one possible successor. *)
Definition cs_chain_def:
  cs_chain n = GENLIST (λi. if SUC i < n then CSEnv [SUC i] else CSLoss) n
End

Theorem cs_chain_round:
  !k i. MEM i (cs_round (cs_chain n) k) <=> i+k < n
Proof
  Induct >- simp[cs_round_def,cs_chain_def,MEM_COUNT_LIST] >>
  gen_tac >> simp[cs_round_def,cs_step_member] >>
  Cases_on `i < n` >> simp[cs_chain_def,EL_GENLIST] >>
  Cases_on `SUC i < n` >> simp[cs_accept_def,cs_guard_def,GSYM cs_chain_def] >> decide_tac
QED

Theorem cs_chain_needs_all_rounds:
  cs_solve (cs_chain n) = [] /\
  (!k. k < n ==> cs_round (cs_chain n) k <> cs_solve (cs_chain n))
Proof
  `!i. ~MEM i (cs_solve (cs_chain n))` by
    (pure_rewrite_tac[cs_solve_def,cs_chain_round] >> simp[cs_chain_def]) >>
  Cases_on `cs_solve (cs_chain n)` >> gvs[] >| [ALL_TAC, metis_tac[]] >>
  rpt strip_tac >>
  `MEM 0 (cs_round (cs_chain n) k)` by simp[cs_chain_round] >> gvs[]
QED
