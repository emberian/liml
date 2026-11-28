Theory requestGrowthCover
Ancestors
  list pair alist option rich_list

(* The two shores use separate name spaces. A seam names an old case in
   its first coordinate and a declared fresh case in its second. *)
Definition rg_shape_def:
  rg_shape (old : (num # 'a) list) (fresh : num list)
           (donors : (num # 'a) list) (seams : (num # num) list) <=>
    ALL_DISTINCT (MAP FST old) /\ ALL_DISTINCT fresh /\
    ALL_DISTINCT (MAP FST donors) /\
    EVERY (\k. MEM k fresh) (MAP FST donors) /\
    EVERY (\s. MEM (FST s) (MAP FST old) /\ MEM (SND s) fresh) seams
End

Definition rg_missing_def:
  rg_missing (fresh : num list) (donors : (num # 'a) list) =
    FILTER (\k. ~MEM k (MAP FST donors)) fresh
End

Theorem rg_missing_mem:
  MEM k (rg_missing fresh donors) <=>
  MEM k fresh /\ ~MEM k (MAP FST donors)
Proof
  simp[rg_missing_def,MEM_FILTER] >> metis_tac[]
QED

Theorem rg_missing_lookup:
  MEM k (rg_missing fresh donors) <=>
  MEM k fresh /\ ALOOKUP donors k = NONE
Proof
  simp[rg_missing_mem,ALOOKUP_NONE]
QED

Theorem rg_missing_empty:
  (rg_missing fresh donors = []) <=>
  !k. MEM k fresh ==> MEM k (MAP FST donors)
Proof
  simp[rg_missing_def,FILTER_EQ_NIL,EVERY_MEM]
QED

Theorem rg_fresh_total:
  (rg_missing fresh donors = []) <=>
  !k. MEM k fresh ==> ?branch. ALOOKUP donors k = SOME branch
Proof
  simp[rg_missing_empty] >> metis_tac[ALOOKUP_NONE,option_CASES,NOT_SOME_NONE]
QED

Theorem rg_old_lookup:
  rg_shape old fresh donors seams /\ MEM (k,branch) old ==>
  ALOOKUP old k = SOME branch
Proof
  simp[rg_shape_def] >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM]
QED

Theorem rg_donor_lookup:
  rg_shape old fresh donors seams /\ MEM (k,branch) donors ==>
  ALOOKUP donors k = SOME branch
Proof
  simp[rg_shape_def] >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM]
QED

(* Inserting a batch asks only for branches still missing after that batch.
   The equality preserves the order of the declared future cases. *)
Theorem rg_missing_batch:
  rg_missing fresh (batch ++ donors) =
  FILTER (\k. ~MEM k (MAP FST batch)) (rg_missing fresh donors)
Proof
  simp[rg_missing_def,MAP_APPEND,MEM_APPEND,FILTER_FILTER]
QED

Theorem rg_missing_insert:
  rg_missing fresh ((k,branch)::donors) =
  FILTER (\i. i <> k) (rg_missing fresh donors)
Proof
  mp_tac (Q.INST [`batch` |-> `[(k,branch)]`] rg_missing_batch) >>
  simp[]
QED

Theorem rg_shape_insert:
  rg_shape old fresh ((k,branch)::donors) seams <=>
  rg_shape old fresh donors seams /\ MEM k fresh /\ ~MEM k (MAP FST donors)
Proof
  simp[rg_shape_def] >> metis_tac[]
QED

Theorem rg_supply_hole:
  rg_shape old fresh donors seams /\ MEM k (rg_missing fresh donors) ==>
  rg_shape old fresh ((k,branch)::donors) seams /\
  rg_missing fresh ((k,branch)::donors) = FILTER (\i. i <> k) (rg_missing fresh donors)
Proof
  simp[rg_missing_mem,rg_missing_insert,rg_shape_insert]
QED

Theorem rg_conflicting_duplicate:
  MEM k (MAP FST donors) ==> ~rg_shape old fresh ((k,branch)::donors) seams
Proof
  simp[rg_shape_insert]
QED

Theorem rg_missing_extensional:
  !fresh. (!k. MEM k fresh ==> (MEM k (MAP FST ds) <=> MEM k (MAP FST es))) ==>
  rg_missing fresh ds = rg_missing fresh es
Proof
  Induct >> simp[rg_missing_def] >>
  rw[] >> fs[rg_missing_def] >> metis_tac[]
QED

Theorem rg_missing_monotone:
  (!k. MEM k fresh /\ MEM k (MAP FST ds) ==> MEM k (MAP FST es)) ==>
  !k. MEM k (rg_missing fresh es) ==> MEM k (rg_missing fresh ds)
Proof
  simp[rg_missing_mem] >> metis_tac[]
QED

Theorem rg_old_unique:
  rg_shape old fresh donors seams /\ MEM (k,b1) old /\ MEM (k,b2) old ==>
  b1 = b2
Proof
  metis_tac[rg_old_lookup,SOME_11]
QED

Theorem rg_donor_unique:
  rg_shape old fresh donors seams /\ MEM (k,b1) donors /\ MEM (k,b2) donors ==>
  b1 = b2
Proof
  metis_tac[rg_donor_lookup,SOME_11]
QED

Theorem rg_total_seams:
  rg_shape old fresh donors seams /\ rg_missing fresh donors = [] ==>
  !s t. MEM (s,t) seams ==>
    (?b. ALOOKUP old s = SOME b) /\ (?b. ALOOKUP donors t = SOME b)
Proof
  simp[rg_shape_def,EVERY_MEM,FORALL_PROD,rg_fresh_total] >>
  metis_tac[ALOOKUP_NONE,option_CASES,NOT_SOME_NONE]
QED
