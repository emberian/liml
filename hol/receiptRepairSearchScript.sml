Theory receiptRepairSearch
Ancestors receiptRepairAntichain receiptRepairResidual list rich_list pred_set

(* Each chosen token must still have a clause that only it can pay. *)
Definition rrs_live_def:
  rrs_live p chosen <=> EVERY (λt. EXISTS (rrp_private chosen t) p) chosen
End

Theorem rrs_live_down:
  rrp_minimal p goal /\ set chosen SUBSET set goal ==> rrs_live p chosen
Proof
  simp[rrs_live_def,rrp_minimal_def,rrp_private_def,EVERY_MEM,EXISTS_MEM,SUBSET_DEF] >>
  metis_tac[]
QED

Theorem rrs_empty:
  rrr_after chosen p = [] <=> rrp_authorizes p chosen
Proof
  simp[rrr_after_def,FILTER_EQ_NIL,EVERY_MEM,EXISTS_MEM,rrp_funds_def,combinTheory.o_DEF] >>
  metis_tac[]
QED

(* Visit branches in the supplied order of the first uncovered clause.
   Fuel counts branch steps. Even at zero, a completed bank is emitted. *)
Definition rrs_visit_def:
  rrs_visit descend p chosen =
    if rrs_live p chosen then
      case rrr_after chosen p of
        [] => [chosen]
      | row::tail => FLAT (MAP (λt. descend (chosen ++ [t])) (nub row))
    else []
End

Definition rrs_walk_def:
  rrs_walk 0 p chosen = rrs_visit (λnext. []) p chosen /\
  rrs_walk (SUC n) p chosen = rrs_visit (rrs_walk n p) p chosen
End

Theorem rrs_visit_empty:
  rrr_after chosen p = [] ==>
  (MEM bank (rrs_visit d p chosen) <=> rrs_live p chosen /\ bank = chosen)
Proof rw[rrs_visit_def] >> simp[]
QED

Theorem rrs_visit_row:
  rrr_after chosen p = row::tail ==>
  (MEM bank (rrs_visit d p chosen) <=>
   rrs_live p chosen /\ ?t. MEM t row /\ MEM bank (d (chosen ++ [t])))
Proof rw[rrs_visit_def] >> simp[MEM_FLAT,MEM_MAP,MEM_nub,PULL_EXISTS] >> metis_tac[]
QED

Theorem rrs_step_budget:
  rrr_after chosen p = row::tail /\ MEM t row ==>
  LENGTH (rrr_after (chosen ++ [t]) p) <= LENGTH tail
Proof
  strip_tac >> simp[GSYM rrr_after_comp] >>
  simp[rrr_after_def,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF,LENGTH_FILTER_LEQ]
QED

Theorem rrs_goal_meets_row:
  rrp_minimal p goal /\ rrr_after chosen p = row::tail ==>
  ?t. MEM t row /\ MEM t goal
Proof
  strip_tac >>
  `MEM row (rrr_after chosen p)` by simp[] >>
  fs[rrp_minimal_def,rrr_after_def,MEM_FILTER,rrp_funds_def] >> metis_tac[]
QED

Theorem rrs_done:
  rrp_minimal p goal /\ set chosen SUBSET set goal /\ rrr_after chosen p = [] ==>
  set chosen = set goal
Proof
  simp[rrs_empty,rrp_minimal_exact] >> metis_tac[PSUBSET_DEF]
QED

Theorem rrs_walk_sound:
  !n chosen bank. MEM bank (rrs_walk n p chosen) ==>
    rrp_minimal p bank /\ set chosen SUBSET set bank
Proof
  Induct >> rpt gen_tac >> simp[rrs_walk_def] >>
  Cases_on `rrr_after chosen p`
  >- (simp[rrs_visit_empty] >> rw[] >> fs[rrs_empty,rrp_minimal_def,rrs_live_def])
  >- (Cases_on `rrs_live p chosen` >> simp[rrs_visit_def,MEM_FLAT,MEM_MAP,PULL_EXISTS])
  >- (simp[rrs_visit_empty] >> rw[] >> fs[rrs_empty,rrp_minimal_def,rrs_live_def]) >>
  `!x:num. set chosen SUBSET set (chosen ++ [x])` by simp[SUBSET_DEF] >>
  `MEM bank (rrs_visit (rrs_walk n p) p chosen) <=>
   rrs_live p chosen /\ ?x. MEM x h /\ MEM bank (rrs_walk n p (chosen ++ [x]))`
    by metis_tac[rrs_visit_row] >>
  metis_tac[SUBSET_TRANS]
QED

(* Every prefix contained in a minimum can follow some branch to that
   minimum. The candidate's own private clauses justify all prune tests
   along this path. The budget is the number of remaining clauses. *)
Theorem rrs_walk_complete:
  !n chosen. LENGTH (rrr_after chosen p) <= n /\
    rrp_minimal p goal /\ set chosen SUBSET set goal ==>
    ?b. MEM b (rrs_walk n p chosen) /\ set b = set goal
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `rrs_live p chosen` by metis_tac[rrs_live_down] >>
  Cases_on `rrr_after chosen p`
  >- (qexists_tac `chosen` >> simp[rrs_walk_def,rrs_visit_empty] >> metis_tac[rrs_done])
  >- fs[]
  >- (qexists_tac `chosen` >> simp[rrs_walk_def,rrs_visit_empty] >> metis_tac[rrs_done]) >>
  rename1 `rrr_after chosen p = row::tail` >>
  `?t. MEM t row /\ MEM t goal` by metis_tac[rrs_goal_meets_row] >>
  `LENGTH (rrr_after (chosen ++ [t]) p) <= LENGTH tail` by metis_tac[rrs_step_budget] >>
  `set (chosen ++ [t]) SUBSET set goal` by (fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  first_x_assum (qspec_then `chosen ++ [t]` mp_tac) >>
  fs[] >> strip_tac >> qexists_tac `b` >>
  simp[rrs_walk_def,rrs_visit_def,MEM_FLAT,MEM_MAP,MEM_nub,PULL_EXISTS] >> metis_tac[]
QED

(* A finite representation of Python's shared emitted set. Every branch
   sees the emissions of all earlier branches. *)
Definition rrs_same_def:
  rrs_same (a:num list) b <=>
    EVERY (λt. MEM t b) a /\ EVERY (λt. MEM t a) b
End

Theorem rrs_same_exact:
  rrs_same a b <=> set a = set b
Proof simp[rrs_same_def,EVERY_MEM,EXTENSION] >> metis_tac[]
QED

Theorem rrs_seen:
  EXISTS (rrs_same b) seen <=> MEM (set b) (MAP set seen)
Proof simp[EXISTS_MEM,rrs_same_exact,MEM_MAP] >> metis_tac[]
QED

Definition rrs_emit_def:
  rrs_emit seen [] = [] /\
  rrs_emit seen (b::bs) =
    if EXISTS (rrs_same b) seen then rrs_emit seen bs
    else b :: rrs_emit (b::seen) bs
End

Theorem rrs_emit_exact:
  !bs seen. (MEM s (MAP set (rrs_emit seen bs)) <=>
             MEM s (MAP set bs) /\ ~MEM s (MAP set seen))
Proof
  Induct >> simp[rrs_emit_def] >> rpt gen_tac >>
  Cases_on `MEM (set h) (MAP set seen)` >> simp[rrs_seen] >> metis_tac[]
QED

Theorem rrs_emit_unique:
  !bs seen. ALL_DISTINCT (MAP set (rrs_emit seen bs))
Proof
  Induct >> simp[rrs_emit_def] >> rpt gen_tac >> IF_CASES_TAC >> simp[rrs_emit_exact]
QED

Definition rrs_banks_def:
  rrs_banks p = rrs_emit [] (rrs_walk (LENGTH p) p [])
End

Theorem rrs_banks_unique:
  ALL_DISTINCT (MAP set (rrs_banks p))
Proof simp[rrs_banks_def,rrs_emit_unique]
QED

Theorem rrs_banks_exact:
  MEM s (MAP set (rrs_banks p)) <=> MEM s (MAP set (rrp_banks p))
Proof
  rewrite_tac[rrs_banks_def,rrs_emit_exact] >> simp[MEM_MAP] >> eq_tac >> strip_tac
  >- (drule rrs_walk_sound >> strip_tac >> fs[rrp_minimal_exact] >>
      metis_tac[rrp_banks_exact]) >>
  `rrp_minimal p y` by metis_tac[rrp_minimal_exact,rrp_banks_exact] >>
  `!rows. rrr_after [] rows = rows` by
    (Induct >> simp[rrr_after_def,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF]) >>
  `?b. MEM b (rrs_walk (LENGTH p) p []) /\ set b = set y`
    by (irule rrs_walk_complete >> simp[]) >>
  metis_tac[]
QED

Definition rrs_extensions_def:
  rrs_extensions held p = rrs_banks (rrr_after held p)
End

Theorem rrs_extensions_exact:
  MEM extra (MAP set (rrs_extensions held p)) <=>
    rrp_funds p (set held UNION extra) /\
    !u. u PSUBSET extra ==> ~rrp_funds p (set held UNION u)
Proof
  rewrite_tac[rrs_extensions_def,rrs_banks_exact] >>
  mp_tac (Q.INST [`plan` |-> `rrr_after held p`,`s` |-> `extra`] rrp_banks_exact) >>
  rewrite_tac[rrr_after_exact,MEM_MAP] >> metis_tac[]
QED

(* The raw traversal reaches {1,2} twice through different first choices.
   The global emission history retains the first occurrence. *)
Theorem rrs_duplicate_paths:
  let p = [[1;2];[1;3];[2;4]] in
    rrs_walk 3 p [] = [[1;2];[1;4];[2;1];[2;3]] /\
    rrs_banks p = [[1;2];[1;4];[2;3]]
Proof EVAL_TAC
QED
