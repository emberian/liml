Theory receiptRepairAntichain
Ancestors
  dependentRepairSupport list pred_set

(* Every clause needs one of its receipt tokens. A token can discharge more
   than one clause. List order and repeated tokens do not affect funding. *)
Definition rrp_authorizes_def:
  rrp_authorizes (plan:num list list) (bank:num list) <=>
    EVERY (λcl. EXISTS (λt. MEM t bank) cl) plan
End

Definition rrp_funds_def:
  rrp_funds (plan:num list list) (s:num set) <=>
    !cl. MEM cl plan ==> ?t. MEM t cl /\ t IN s
End

Theorem rrp_authorizes_exact[simp]:
  rrp_authorizes plan bank <=> rrp_funds plan (set bank)
Proof simp[rrp_authorizes_def,rrp_funds_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem rrp_up:
  drs_up U (rrp_funds plan)
Proof simp[drs_up_def,rrp_funds_def,SUBSET_DEF] >> metis_tac[]
QED

(* A private clause for t is paid by t and by no other token in this bank.
   Testing a proposed bank only scans the input clauses and tokens. *)
Definition rrp_private_def:
  rrp_private bank (t:num) cl <=>
    MEM t cl /\ EVERY (λu. u = t \/ ~MEM u bank) cl
End

Definition rrp_minimal_def:
  rrp_minimal plan bank <=>
    rrp_authorizes plan bank /\ EVERY (λt. EXISTS (rrp_private bank t) plan) bank
End

Theorem rrp_private_exact:
  rrp_funds plan (set bank) ==>
    ((EXISTS (rrp_private bank t) plan) <=> ~rrp_funds plan (set bank DELETE t))
Proof
  simp[rrp_private_def,rrp_funds_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem rrp_minimal_exact:
  rrp_minimal plan bank <=>
    rrp_funds plan (set bank) /\ !u. u PSUBSET set bank ==> ~rrp_funds plan u
Proof
  `drs_min (set bank) (rrp_funds plan) (set bank) <=>
   rrp_funds plan (set bank) /\
   !t. MEM t bank ==> ~rrp_funds plan (set bank DELETE t)`
    by simp[drs_min_local,rrp_up] >>
  fs[drs_min_def,rrp_minimal_def,EVERY_MEM] >> metis_tac[rrp_private_exact]
QED

Theorem rrp_funds_restrict:
  rrp_funds plan (s INTER set (FLAT plan)) <=> rrp_funds plan s
Proof simp[rrp_funds_def,MEM_FLAT] >> metis_tac[]
QED

Theorem rrp_min_in_plan:
  rrp_funds plan s /\ (!u. u PSUBSET s ==> ~rrp_funds plan u) ==>
    s SUBSET set (FLAT plan)
Proof
  strip_tac >>
  `rrp_funds plan (s INTER set (FLAT plan))` by simp[rrp_funds_restrict] >>
  `(s INTER set (FLAT plan)) SUBSET s` by simp[] >>
  `s INTER set (FLAT plan) = s` by metis_tac[PSUBSET_DEF] >>
  metis_tac[INTER_SUBSET]
QED

Definition rrp_banks_def:
  rrp_banks plan = drs_supports (rrp_authorizes plan) (FLAT plan)
End

Theorem rrp_banks_exact:
  (?xs. MEM xs (rrp_banks plan) /\ set xs = s) <=>
    rrp_funds plan s /\ !u. u PSUBSET s ==> ~rrp_funds plan u
Proof
  `drs_rep (set (FLAT plan)) (rrp_authorizes plan) (rrp_funds plan)`
    by simp[drs_rep_def] >>
  `s IN drs_bundles (drs_supports (rrp_authorizes plan) (FLAT plan)) <=>
     drs_min (set (FLAT plan)) (rrp_funds plan) s`
    by metis_tac[drs_supports_exact,rrp_up] >>
  fs[drs_bundles_def,rrp_banks_def,IN_IMAGE,drs_min_def] >>
  metis_tac[rrp_min_in_plan]
QED

Theorem rrp_banks_unique:
  ALL_DISTINCT (MAP set (rrp_banks plan))
Proof simp[rrp_banks_def,drs_output_unique]
QED

Theorem rrp_generated:
  rrp_authorizes plan bank <=>
    ?xs. MEM xs (rrp_banks plan) /\ set xs SUBSET set bank
Proof
  eq_tac >> strip_tac
  >- (`rrp_funds plan (set bank INTER set (FLAT plan))`
        by fs[rrp_funds_restrict] >>
      `FINITE (set bank INTER set (FLAT plan))` by simp[] >>
      `?m. drs_min (set (FLAT plan)) (rrp_funds plan) m /\
            m SUBSET set bank INTER set (FLAT plan)`
        by metis_tac[drs_extract,INTER_SUBSET] >>
      fs[drs_min_def] >> metis_tac[rrp_banks_exact,SUBSET_TRANS,INTER_SUBSET]) >>
  `rrp_funds plan (set xs)` by metis_tac[rrp_banks_exact] >>
  fs[rrp_funds_def,SUBSET_DEF] >> metis_tac[]
QED

(* Universal quantification over an empty plan is funded by the empty bank.
   An empty clause has no possible payment. The last plan has two incomparable
   minimal sets, including one token that pays two clauses. *)
Theorem rrp_examples:
  rrp_banks [] = [[]] /\ rrp_banks [[]] = [] /\
  rrp_minimal [[1;2];[2;3]] [2] /\
  rrp_minimal [[1;2];[2;3]] [1;3] /\
  ~rrp_minimal [[1;2];[2;3]] [1;2;3]
Proof EVAL_TAC
QED

(* For one repair, try deleting each token once. Losing a private clause
   is permanent as the bank shrinks, so an indispensable token never has
   to be revisited. Removing a token deletes every duplicate occurrence. *)
Definition rrp_trim_def:
  rrp_trim plan [] bank = bank /\
  rrp_trim plan (t::ts) bank =
    let smaller = FILTER (λu. u <> t) bank in
      rrp_trim plan ts (if rrp_authorizes plan smaller then smaller else bank)
End

Theorem rrp_trim_shrinks:
  !ts bank. set (rrp_trim plan ts bank) SUBSET set bank
Proof
  Induct >> simp[rrp_trim_def,LET_THM] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> metis_tac[drs_filter_delete,DELETE_SUBSET,SUBSET_TRANS]
QED

Theorem rrp_trim_funds:
  !ts bank. rrp_authorizes plan bank ==> rrp_authorizes plan (rrp_trim plan ts bank)
Proof
  Induct >> simp[rrp_trim_def,LET_THM] >> rpt strip_tac >> IF_CASES_TAC >> fs[]
QED

Theorem rrp_trim_necessary:
  !ts bank t. MEM t ts /\ MEM t (rrp_trim plan ts bank) ==>
    ~rrp_funds plan (set (rrp_trim plan ts bank) DELETE t)
Proof
  Induct >> simp[rrp_trim_def,LET_THM] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> Cases_on `t = h` >> gvs[]
  >- (`set (rrp_trim plan ts (FILTER (λu. u <> h) bank)) SUBSET
       set (FILTER (λu. u <> h) bank)` by simp[rrp_trim_shrinks] >>
      fs[SUBSET_DEF,MEM_FILTER] >> metis_tac[]) >>
  `set (rrp_trim plan ts bank) SUBSET set bank` by simp[rrp_trim_shrinks] >>
  fs[drs_filter_delete,rrp_funds_def,SUBSET_DEF] >> metis_tac[]
QED

Definition rrp_witness_def:
  rrp_witness plan bank =
    if rrp_authorizes plan bank then SOME (rrp_trim plan bank (nub bank)) else NONE
End

Theorem rrp_witness_exists:
  IS_SOME (rrp_witness plan bank) <=> rrp_authorizes plan bank
Proof simp[rrp_witness_def] >> rw[]
QED

Theorem rrp_witness_sound:
  rrp_witness plan bank = SOME kept ==>
    set kept SUBSET set bank /\ rrp_minimal plan kept
Proof
  rw[rrp_witness_def] >>
  `set (rrp_trim plan bank (nub bank)) SUBSET set bank`
    by metis_tac[rrp_trim_shrinks,nub_set] >>
  simp[rrp_minimal_def,EVERY_MEM] >>
  `rrp_authorizes plan (rrp_trim plan bank (nub bank))`
    by (irule rrp_trim_funds >> simp[]) >>
  fs[SUBSET_DEF] >> metis_tac[rrp_trim_necessary,rrp_authorizes_exact,rrp_private_exact]
QED
