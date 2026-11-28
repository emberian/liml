Theory chartSafetyLedger
Ancestors chartSafetyRank chartSafetyFixpoint list rich_list option pair arithmetic

(* The index here follows the original arena even after a state drops out.
   Both the next region and the rank stamps use the same survival bits. *)
Definition csl_ids_def:
  csl_ids start [] = [] /\
  csl_ids start (b::bs) =
    if b then start::csl_ids (SUC start) bs else csl_ids (SUC start) bs
End

Definition csl_stamp_def:
  csl_stamp n live old = if live \/ IS_SOME old then old else SOME n
End

Definition csl_run_def:
  csl_run 0 arena n region ranks = (region,ranks) /\
  csl_run (SUC fuel) arena n region ranks =
    let bits = MAP (cs_accept region) arena;
        next = csl_ids 0 bits in
    if next = region then (region,ranks)
    else csl_run fuel arena (SUC n) next (MAP2 (csl_stamp (SUC n)) bits ranks)
End

Definition cs_run_ledger_def:
  cs_run_ledger arena =
    csl_run (LENGTH arena) arena 0 (COUNT_LIST (LENGTH arena)) (REPLICATE (LENGTH arena) NONE)
End

Definition cs_ranks_def:
  cs_ranks arena = SND (cs_run_ledger arena)
End

Definition csl_losses_def:
  csl_losses start [] = [] /\
  csl_losses start (mark::marks) =
    case mark of NONE => csl_losses (SUC start) marks
    | SOME r => (start,r)::csl_losses (SUC start) marks
End

Definition cs_ledger_def:
  cs_ledger arena =
    let (wins,marks) = cs_run_ledger arena in (wins,csl_losses 0 marks)
End

Triviality csl_ids_filter:
  !bs n. csl_ids n bs = MAP (λj. n+j) (FILTER (λj. EL j bs) (COUNT_LIST (LENGTH bs)))
Proof
  Induct >> simp[csl_ids_def,COUNT_LIST_def] >> gen_tac >>
  Cases_on `h` >> simp[csl_ids_def,COUNT_LIST_def,FILTER_MAP,MAP_MAP_o,combinTheory.o_DEF,ADD_CLAUSES] >> simp[MAP_EQ_f]
QED

Theorem csl_next:
  csl_ids 0 (MAP (cs_accept region) arena) = cs_step arena region
Proof
  simp[csl_ids_filter,cs_step_def,MAP_ID,FILTER_EQ,MEM_COUNT_LIST,EL_MAP]
QED

(* The specification records ranks only for states already removed. It is
   confined to proofs so the executable loop never calls cs_rank. *)
Definition csl_history_def:
  csl_history arena n = GENLIST
    (λi. if MEM i (cs_round arena n) then NONE else cs_rank arena i) (LENGTH arena)
End

Triviality csl_history_zero:
  csl_history arena 0 = REPLICATE (LENGTH arena) NONE
Proof simp[csl_history_def,LIST_EQ_REWRITE,EL_REPLICATE,EL_GENLIST,cs_round_def,MEM_COUNT_LIST]
QED

Triviality csl_history_done:
  region = cs_solve arena /\ region = cs_round arena n ==>
    csl_history arena n = MAP (cs_rank arena) (COUNT_LIST (LENGTH arena))
Proof
  strip_tac >> simp[csl_history_def,LIST_EQ_REWRITE,EL_MAP,EL_GENLIST,COUNT_LIST_GENLIST] >>
  rw[] >> metis_tac[cs_rank_none]
QED

Triviality csl_loss:
  SUC n <= LENGTH arena /\ MEM i (cs_round arena n) /\
  ~MEM i (cs_round arena (SUC n)) ==> cs_rank arena i = SOME (SUC n)
Proof
  rw[cs_rank_some] >> metis_tac[LESS_EQ_IFF_LESS_SUC,cs_round_mono]
QED

Triviality csl_survival:
  i < LENGTH arena ==>
  (cs_accept (cs_round arena n) (EL i arena) <=> MEM i (cs_round arena (SUC n)))
Proof simp[cs_round_def,cs_step_member]
QED

Triviality csl_update:
  SUC n <= LENGTH arena ==>
  MAP2 (csl_stamp (SUC n)) (MAP (cs_accept (cs_round arena n)) arena)
    (csl_history arena n) = csl_history arena (SUC n)
Proof
  simp[csl_history_def,LIST_EQ_REWRITE,EL_MAP2,EL_MAP,EL_GENLIST] >>
  strip_tac >> rpt strip_tac >> simp[csl_survival] >>
  Cases_on `MEM x (cs_round arena (SUC n))` >> Cases_on `MEM x (cs_round arena n)` >>
  gvs[csl_stamp_def] >>
  metis_tac[csl_loss,cs_round_mono,LESS_EQ_SUC_REFL,cs_rank_none,cs_solve_def,IS_SOME_EXISTS,
            option_nchotomy,LESS_IMP_LESS_OR_EQ,LESS_EQ_TRANS]
QED

Triviality csl_stable:
  !k n. cs_round arena (SUC n) = cs_round arena n ==>
    cs_round arena (n+k) = cs_round arena n
Proof
  Induct >- simp[] >> gen_tac >> disch_tac >>
  first_x_assum drule >> simp[ADD_CLAUSES,cs_round_def,ADD_COMM] >>
  metis_tac[cs_round_def,ADD_COMM]
QED

Theorem csl_run_correct:
  !fuel n. n + fuel = LENGTH arena ==>
    csl_run fuel arena n (cs_round arena n) (csl_history arena n) =
    (cs_solve arena, MAP (cs_rank arena) (COUNT_LIST (LENGTH arena)))
Proof
  Induct
  >- (simp[csl_run_def] >> rw[] >> simp[GSYM cs_solve_def] >> metis_tac[csl_history_done,cs_solve_def]) >>
  rpt strip_tac >>
  `cs_step arena (cs_round arena n) = cs_round arena (SUC n)` by simp[cs_round_def] >>
  simp[Once csl_run_def,LET_THM,csl_next] >>
  Cases_on `cs_round arena (SUC n) = cs_round arena n` >> simp[]
  >- (`cs_round arena n = cs_solve arena` by metis_tac[csl_stable,cs_solve_def] >>
      simp[] >> metis_tac[csl_history_done]) >>
  `SUC n <= LENGTH arena /\ SUC n + fuel = LENGTH arena` by decide_tac >>
  simp[csl_update]
QED

Theorem cs_run_ledger_correct:
  cs_run_ledger arena = (cs_solve arena,MAP (cs_rank arena) (COUNT_LIST (LENGTH arena)))
Proof
  mp_tac (Q.SPECL [`LENGTH (arena:cs_node list)`,`0`] csl_run_correct) >>
  simp[cs_run_ledger_def,csl_history_zero,cs_round_def]
QED

Theorem cs_ranks_correct:
  cs_ranks arena = MAP (cs_rank arena) (COUNT_LIST (LENGTH arena))
Proof simp[cs_ranks_def,cs_run_ledger_correct]
QED

Theorem cs_ledger_correct:
  cs_ledger arena = (cs_solve arena,csl_losses 0 (MAP (cs_rank arena) (COUNT_LIST (LENGTH arena))))
Proof simp[cs_ledger_def,cs_run_ledger_correct]
QED

Theorem csl_loss_indices:
  !marks start. MAP FST (csl_losses start marks) = csl_ids start (MAP IS_SOME marks)
Proof Induct >> simp[csl_losses_def,csl_ids_def] >> Cases_on `h` >> simp[csl_ids_def]
QED
