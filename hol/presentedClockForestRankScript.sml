Theory presentedClockForestRank
Ancestors presentedClockComponents list pred_set arithmetic

Definition pcf_rank_def:
  pcf_rank n edges = CARD (set (pcp_components n edges))
End

Theorem pcf_rank_empty[simp]:
  pcf_rank n [] = n
Proof
  `set (GENLIST I n) = count n` by simp[EXTENSION,MEM_GENLIST] >>
  simp[pcf_rank_def]
QED

Triviality pcf_replace_set:
  loser <> winner /\ MEM winner ls ==>
  set (MAP (pcp_replace loser winner) ls) = set ls DELETE loser
Proof
  rw[EXTENSION,MEM_MAP] >> eq_tac >> rw[pcp_replace_def] >>
  gvs[pcp_replace_def] >> metis_tac[]
QED

Triviality pcf_lose_one:
  MEM loser ls /\ MEM winner ls /\ loser <> winner ==>
  SUC (CARD (set (MAP (pcp_replace loser winner) ls))) = CARD (set ls)
Proof
  strip_tac >> simp[pcf_replace_set,CARD_DELETE] >>
  `CARD (set ls) <> 0` by (simp[CARD_EQ_0] >> Cases_on `ls` >> gvs[]) >>
  decide_tac
QED

Theorem pcf_rank_join:
  a < n /\ b < n /\ EL a (pcp_components n es) <> EL b (pcp_components n es) ==>
  SUC (pcf_rank n (es ++ [(a,b)])) = pcf_rank n es
Proof
  strip_tac >> simp[GSYM SNOC_APPEND,pcf_rank_def,pcp_join_def,LET_THM] >>
  irule pcf_lose_one >>
  `MEM (EL a (pcp_components n es)) (pcp_components n es) /\
   MEM (EL b (pcp_components n es)) (pcp_components n es)` by
    metis_tac[MEM_EL,pcp_components_length] >>
  rw[MAX_DEF,MIN_DEF] >> decide_tac
QED

Theorem pcf_rank_positive:
  0 < n ==> 0 < pcf_rank n es
Proof
  strip_tac >> simp[pcf_rank_def,arithmeticTheory.GREATER_DEF,GSYM NOT_ZERO_LT_ZERO,
                    CARD_EQ_0] >>
  metis_tac[pcp_components_length,LENGTH,NOT_ZERO_LT_ZERO]
QED

Theorem pcf_rank_step_bound:
  pcf_rank n es <= SUC (pcf_rank n (es ++ [(a,b)]))
Proof
  Cases_on `a < n /\ b < n`
  >- (Cases_on `EL a (pcp_components n es) = EL b (pcp_components n es)`
      >- (`!k. pcp_replace k k = I` by rw[FUN_EQ_THM,pcp_replace_def] >>
          simp[GSYM SNOC_APPEND,pcf_rank_def,pcp_join_def,LET_THM,MAP_ID_I]) >>
      metis_tac[pcf_rank_join,LESS_EQ_REFL]) >>
  simp[GSYM SNOC_APPEND,pcf_rank_def,pcp_join_def]
QED
