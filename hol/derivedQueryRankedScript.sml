Theory derivedQueryRanked
Ancestors
  derivedQueryFixedPoint derivedQueryLexical derivedQueryRepair frontierReplay frontierObservation
  frontierContinuity
  list pair sum option alist arithmetic

(* Distance in the compiled network is a routing address. Keep it out of the
   observed source tape even when a resident branches on a returned proof. *)
Definition dqr_import_def:
  dqr_import primitive distance k =
    if primitive k then INL k else INR (SUC distance,k)
End

Definition dqr_erase_def:
  dqr_erase (INL k) = k /\ dqr_erase (INR (n:num,k)) = k
End

Definition dqr_lookup_def:
  dqr_lookup table n q = OPTION_BIND (ALOOKUP table n) (λenv. env q)
End

Definition dqr_cut_def:
  dqr_cut facts table (INL k) = facts k /\
  dqr_cut facts table (INR (n,k)) = dqr_lookup table n k
End

Definition dqr_names_def:
  dqr_names name step s =
    case step s of INL result => INL result
      | INR (q,k) => INR (name q,k)
End

Definition dqr_tape_def:
  dqr_tape name tape = MAP (λ(q,a). (name q,a)) tape
End

(* The continuation itself may compute its next key from this answer. *)
Theorem dqr_walk_names:
  !n s. af_walk (dqr_names name step) db n s =
    let (t,u) = af_walk step (db o name) n s in (dqr_tape name t,u)
Proof
  Induct >- simp[af_walk_def,dqr_tape_def] >>
  gen_tac >> Cases_on `step s` >- simp[af_walk_def,af_transition_def,dqr_names_def,dqr_tape_def] >>
  PairCases_on `y` >> Cases_on `db (name y0)` >>
  simp[af_walk_def,af_transition_def,dqr_names_def,dqr_tape_def] >>
  Cases_on `af_walk step (db o name) n (y1 x)` >> simp[]
QED

Definition dqr_finish_def:
  dqr_finish publish step (t,u) =
    case step u of INL result => publish t result | INR req => NONE
End

Definition dqr_eval_def:
  dqr_eval step entry publish budget db q =
    dqr_finish (publish q) (step q) (af_walk (step q) db (budget q) (entry q))
End

Definition dqr_compiled_def:
  dqr_compiled primitive step entry publish budget distance physical q =
    let worker = dqr_names (dqr_import primitive distance) (step q)
    in dqr_finish (λt. publish q (dqr_tape dqr_erase t)) worker
        (af_walk worker physical (budget q) (entry q))
End

Triviality dqr_tape_erases:
  !t. dqr_tape dqr_erase (dqr_tape (dqr_import primitive i) t) = t
Proof
  Induct >- simp[dqr_tape_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `primitive h0` >> fs[dqr_tape_def,dqr_import_def,dqr_erase_def]
QED

Theorem dqr_lower_body:
  dqr_compiled primitive step entry publish budget i physical =
  dqr_eval step entry publish budget (physical o dqr_import primitive i)
Proof
  rw[FUN_EQ_THM,dqr_compiled_def,dqr_eval_def,dqr_walk_names] >>
  pairarg_tac >> simp[dqr_finish_def,dqr_names_def,dqr_tape_erases] >>
  Cases_on `step x u` >> simp[] >> PairCases_on `y` >> simp[]
QED

Definition dqr_equations_def:
  dqr_equations primitive facts step entry publish budget env =
    dqr_eval step entry publish budget (λq. if primitive q then facts q else env q)
End

(* A finite table of separately callable residents. Every recursive edge
   targets the immediately deeper table row. The boundary has no row. *)
Definition dqr_build_def:
  dqr_build primitive facts step entry publish budget 0 distance = [] /\
  dqr_build primitive facts step entry publish budget (SUC n) distance =
    let rest = dqr_build primitive facts step entry publish budget n (SUC distance)
    in (distance,dqr_compiled primitive step entry publish budget distance
        (dqr_cut facts rest))::rest
End

Theorem dqr_lower_stage:
  !n distance.
   dqr_lookup (dqr_build primitive facts step entry publish budget n distance) distance =
     dq_stage (dqr_equations primitive facts step entry publish budget) n
Proof
  Induct >- simp[FUN_EQ_THM,dqr_build_def,dqr_lookup_def,dq_stage_def] >>
  gen_tac >> simp[FUN_EQ_THM,dqr_build_def,dqr_lookup_def,dq_stage_def,
                   dqr_lower_body,dqr_equations_def] >>
  gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> rw[FUN_EQ_THM,dqr_import_def,dqr_cut_def] >>
  Cases_on `primitive q` >> simp[dqr_cut_def]
QED

Theorem dqr_acyclic_names:
  !n d. MAP FST (dqr_build prim facts step entry public budget n d) =
          GENLIST (λi. d+i) n
Proof
  Induct >> simp[dqr_build_def,GENLIST_CONS] >>
  gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,ADD_CLAUSES,ADD_COMM]
QED

(* A positive publication filters failed, ill-typed and unfinished programs.
   Only exact finite terminal tapes may establish an answer. *)
Theorem dqr_eval_result:
  dqr_eval step entry publish budget db q = SOME a <=>
    ?t r. fo_terminal (step q) db (entry q) t r /\ LENGTH t <= budget q /\
          publish q t r = SOME a
Proof
  simp[dqr_eval_def] >> Cases_on `af_walk (step q) db (budget q) (entry q)` >>
  simp[dqr_finish_def] >>
  `LENGTH q' <= budget q` by metis_tac[dq_walk_bound,FST] >>
  Cases_on `step q r` >> simp[] >>
  metis_tac[dq_terminal_walk,fo_terminal_run,af_walk_sound,PAIR_EQ,INL_11,sum_distinct]
QED

Theorem dqr_eval_continuous:
  dq_continuous (dqr_eval step entry publish budget)
Proof
  rw[dq_continuous_def]
  >- (rw[afc_le_def] >> fs[dqr_eval_result,fo_terminal_run] >> metis_tac[afc_run_mono]) >>
  simp[dqr_eval_result,fo_terminal_run] >> metis_tac[afc_run_limit]
QED

Theorem dqr_import_continuous:
  dq_continuous (λenv q. if primitive q then facts q else env q)
Proof
  rw[dq_continuous_def] >- (rw[afc_le_def] >> metis_tac[afc_le_def]) >>
  rw[] >> fs[afc_union_value,afc_value_def] >> metis_tac[afc_directed_def]
QED

Theorem dqr_semantics:
  dq_continuous (dqr_equations prim facts step entry publish budget)
Proof
  `dqr_equations prim facts step entry publish budget =
    dqr_eval step entry publish budget o (λenv q. if prim q then facts q else env q)`
      by simp[FUN_EQ_THM,dqr_equations_def] >>
  metis_tac[dq_composite_continuous,dqr_import_continuous,dqr_eval_continuous]
QED

Theorem dqr_complete_lowering:
  dq_fix (dqr_equations primitive facts step entry publish budget) q = SOME a <=>
    ?n. dqr_lookup (dqr_build primitive facts step entry publish budget n 0) 0 q = SOME a
Proof simp[dqr_lower_stage,dqr_semantics,dq_finite_unfolding]
QED
