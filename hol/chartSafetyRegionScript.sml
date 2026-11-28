Theory chartSafetyRegion
Ancestors chartSafetyFixpoint chartSafetyArena list rich_list pair option arithmetic alist pred_set

(* To audit a claimed rank r, allow every state except those already known
   to lose at a strictly smaller rank. Failure against that generous set is
   enough: a resident has no move that avoids a lower-rank outcome. *)
Definition cgc_before_def:
  cgc_before (ranks:(num # num) list) r i <=>
    EXISTS (λ(j,k). i = j /\ k < r) ranks
End
Definition cgc_trial_def:
  cgc_trial n ranks r = FILTER (λi. ~cgc_before ranks r i) (COUNT_LIST n)
End
Definition cgc_partition_def:
  cgc_partition n win ranks <=>
    ALL_DISTINCT (win ++ MAP FST ranks) /\
    EVERY (λi. i < n) (win ++ MAP FST ranks) /\
    EVERY (λi. MEM i win \/ MEM i (MAP FST ranks)) (COUNT_LIST n)
End
Definition cgc_refutes_def:
  cgc_refutes arena ranks <=>
    EVERY (λ(i,r). 0 < r /\ i < LENGTH arena /\
      ~cs_accept (cgc_trial (LENGTH arena) ranks r) (cg_nth CSLoss arena i)) ranks
End
Definition cgc_region_def:
  cgc_region arena win ranks <=>
    cgc_partition (LENGTH arena) win ranks /\ cgc_refutes arena ranks /\
    EVERY (λi. cs_accept win (cg_nth CSLoss arena i)) win
End

Theorem cgc_trial_mem:
  MEM i (cgc_trial n ranks r) <=>
    i < n /\ !k. MEM (i,k) ranks ==> r <= k
Proof
  simp[cgc_trial_def,MEM_FILTER,MEM_COUNT_LIST,cgc_before_def,EXISTS_MEM,EXISTS_PROD] >>
  metis_tac[NOT_LESS]
QED

Theorem cgc_refutes_entry:
  cgc_refutes arena ranks /\ MEM (i,r) ranks ==>
    i < LENGTH arena /\ ~cs_accept (cgc_trial (LENGTH arena) ranks r) (EL i arena)
Proof simp[cgc_refutes_def,EVERY_MEM,FORALL_PROD] >> metis_tac[cg_nth_el]
QED

Theorem cgc_losing_sound:
  !r i. cgc_refutes arena ranks /\ MEM (i,r) ranks ==> ~MEM i (cs_solve arena)
Proof
  completeInduct_on `r` >> rpt strip_tac >>
  `set (cs_solve arena) SUBSET set (cgc_trial (LENGTH arena) ranks r)` by
    (simp[SUBSET_DEF,cgc_trial_mem] >> rpt strip_tac >>
     metis_tac[cs_solve_member,NOT_LESS]) >>
  metis_tac[cgc_refutes_entry,cs_solve_member,cs_accept_mono]
QED

Theorem cgc_winning_sound:
  cgc_region arena win ranks ==> set win SUBSET set (cs_solve arena)
Proof
  strip_tac >> irule cs_greatest >>
  fs[cgc_region_def,cgc_partition_def,EVERY_MEM,SUBSET_DEF,cs_step_member] >>
  metis_tac[cg_nth_el,MEM_APPEND]
QED

Theorem cgc_region_exact:
  cgc_region arena win ranks ==> (MEM i win <=> MEM i (cs_solve arena))
Proof
  strip_tac >> imp_res_tac cgc_winning_sound >>
  fs[SUBSET_DEF,cgc_region_def,cgc_partition_def,EVERY_MEM,MEM_COUNT_LIST,MEM_MAP,
     EXISTS_PROD] >>
  metis_tac[cgc_losing_sound,cs_solve_member]
QED

