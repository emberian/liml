Theory requestGrowthMinimum
Ancestors
  requestGrowthCover list pair alist option rich_list

Theorem rg_batch_covers:
  (rg_missing fresh (batch ++ donors) = []) <=>
  !k. MEM k (rg_missing fresh donors) ==> MEM k (MAP FST batch)
Proof
  simp[rg_missing_batch,FILTER_EQ_NIL,EVERY_MEM]
QED

Theorem rg_missing_distinct:
  ALL_DISTINCT fresh ==> ALL_DISTINCT (rg_missing fresh donors)
Proof
  simp[rg_missing_def,FILTER_ALL_DISTINCT]
QED

(* A lower bound on the number of branch rows required from other vats.
   Rows with a mismatched body can still be refused by the seam checker. *)
Theorem rg_minimum_batch_size:
  ALL_DISTINCT fresh /\ rg_missing fresh (batch ++ donors) = [] ==>
  LENGTH (rg_missing fresh donors) <= LENGTH batch
Proof
  rw[rg_batch_covers] >>
  `set (rg_missing fresh donors) SUBSET set (MAP FST batch)`
     by simp[pred_setTheory.SUBSET_DEF] >>
  `CARD (set (rg_missing fresh donors)) <= CARD (set (MAP FST batch))`
     by metis_tac[pred_setTheory.CARD_SUBSET,FINITE_LIST_TO_SET] >>
  `CARD (set (rg_missing fresh donors)) = LENGTH (rg_missing fresh donors)`
     by metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET,rg_missing_distinct] >>
  `CARD (set (MAP FST batch)) <= LENGTH (MAP FST batch)` by metis_tac[CARD_LIST_TO_SET] >>
  fs[] >> decide_tac
QED

Theorem rg_matched_keys[local]:
  !ks. MAP FST (MAP (\k. (k,donate k)) ks) = ks
Proof
  Induct >> simp[]
QED

Theorem rg_minimum_batch_attained:
  rg_shape old fresh donors seams ==>
  let holes = rg_missing fresh donors;
      batch = MAP (\k. (k,donate k)) holes
  in LENGTH batch = LENGTH holes /\
     rg_shape old fresh (batch ++ donors) seams /\
     rg_missing fresh (batch ++ donors) = []
Proof
  simp[LET_THM,rg_shape_def,rg_batch_covers,MAP_APPEND,rg_matched_keys,
       ALL_DISTINCT_APPEND,EVERY_MEM,rg_missing_mem,rg_missing_distinct] >>
  metis_tac[rg_missing_distinct]
QED
