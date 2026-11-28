Theory chartSafetySurvey
Ancestors chartSafetyFixpoint arithmetic list rich_list pair

(* A selection commits to one physical middle slot. On each callback the
   environment may close or name any currently authorized end. A successful
   response leaves the same commitment in force for the next callback. *)
Definition csu_select_def:
  csu_select m first fixed = CSAct
    (MAP (λj. (j,[SUC j])) (FILTER (λj. first j /\ fixed j) (GENLIST I m)))
End

Definition csu_await_def:
  csu_await m n first direct cover j =
    if first j then CSEnv (SUC m ::
        MAP (λk. if cover j k then SUC j else SUC (SUC m))
            (FILTER direct (GENLIST I n)))
    else CSLoss
End

Definition csu_game_def:
  csu_game m n first direct cover fixed =
    csu_select m first fixed ::
    (GENLIST (csu_await m n first direct cover) m ++ [CSGoal; CSLoss])
End

Theorem csu_length[simp]:
  LENGTH (csu_game m n first direct cover fixed) = SUC (SUC (SUC m))
Proof simp[csu_game_def]
QED

Theorem csu_ready_node[simp]:
  EL 0 (csu_game m n first direct cover fixed) = csu_select m first fixed
Proof simp[csu_game_def]
QED

Theorem csu_await_node[simp]:
  j < m ==> EL (SUC j) (csu_game m n first direct cover fixed) = csu_await m n first direct cover j
Proof simp[csu_game_def,EL_APPEND_EQN,EL_GENLIST]
QED

Theorem csu_terminal_nodes[simp]:
  EL (SUC m) (csu_game m n first direct cover fixed) = CSGoal /\
  EL (SUC (SUC m)) (csu_game m n first direct cover fixed) = CSLoss
Proof simp[csu_game_def,EL_APPEND_EQN]
QED

Theorem csu_select_accept:
  cs_accept region (csu_select m first fixed) <=>
    ?j. j < m /\ first j /\ fixed j /\ MEM (SUC j) region
Proof
  simp[csu_select_def,cs_accept_def,EXISTS_MEM,MEM_MAP,MEM_FILTER,
       MEM_GENLIST,cs_guard_def,PULL_EXISTS] >> metis_tac[]
QED

Theorem csu_await_accept:
  cs_accept region (csu_await m n first direct cover j) <=>
    first j /\ MEM (SUC m) region /\
    !k. k < n /\ direct k ==> MEM (if cover j k then SUC j else SUC (SUC m)) region
Proof
  Cases_on `first j` >>
  simp[csu_await_def,cs_accept_def,cs_guard_def,EVERY_MEM,MEM_MAP,MEM_FILTER,
       MEM_GENLIST,PULL_EXISTS] >> metis_tac[]
QED

(* Three elimination rounds suffice for all survey sizes. The terminals
   settle first, then the already-committed callback, then the initial
   decision whose successor must withstand every callback. *)
Theorem csu_done_round:
  !d. MEM (SUC m) (cs_round (csu_game m n first direct cover fixed) d)
Proof Cases >> simp[cs_round_def,MEM_COUNT_LIST,cs_step_member,cs_accept_def]
QED

Theorem csu_refused_round:
  ~MEM (SUC (SUC m)) (cs_round (csu_game m n first direct cover fixed) (SUC d))
Proof simp[cs_round_def,cs_step_member,cs_accept_def]
QED

Theorem csu_await_all_rounds:
  j < m /\ first j /\ (!k. k < n /\ direct k ==> cover j k) ==>
  !d. MEM (SUC j) (cs_round (csu_game m n first direct cover fixed) d)
Proof
  strip_tac >> Induct >> simp[cs_round_def,MEM_COUNT_LIST,cs_step_member,csu_await_accept] >>
  metis_tac[csu_done_round]
QED

Theorem csu_await_round:
  j < m ==>
  (MEM (SUC j) (cs_round (csu_game m n first direct cover fixed) (SUC (SUC d))) <=>
   first j /\ !k. k < n /\ direct k ==> cover j k)
Proof
  strip_tac >> eq_tac >> strip_tac >| [
    fs[Once cs_round_def,cs_step_member] >> gvs[csu_await_node,csu_await_accept] >>
    rw[] >> CCONTR_TAC >> first_x_assum (qspec_then `k` mp_tac) >> simp[csu_refused_round],
    metis_tac[csu_await_all_rounds]]
QED

Theorem csu_ready_round:
  MEM 0 (cs_round (csu_game m n first direct cover fixed) (SUC (SUC (SUC d)))) <=>
  ?j. j < m /\ first j /\ fixed j /\ !k. k < n /\ direct k ==> cover j k
Proof
  once_rewrite_tac[cs_round_def] >> simp[cs_step_member,csu_select_accept] >> metis_tac[csu_await_round]
QED

Theorem csu_terminals:
  MEM (SUC m) (cs_solve (csu_game m n first direct cover fixed)) /\
  ~MEM (SUC (SUC m)) (cs_solve (csu_game m n first direct cover fixed))
Proof simp[cs_solve_def,csu_done_round,csu_refused_round]
QED

(* A pinned commitment still needs its entry grant at the current cut. *)
Theorem csu_await_iff:
  j < m ==>
  (MEM (SUC j) (cs_solve (csu_game m n first direct cover fixed)) <=>
   first j /\ !k. k < n /\ direct k ==> cover j k)
Proof simp[cs_solve_def,csu_await_round]
QED

(* The same j must be admissible under the chart and cover every directly
   authorized end. A successful answer cannot renegotiate that commitment. *)
Theorem csu_ready_iff:
  MEM 0 (cs_solve (csu_game m n first direct cover fixed)) <=>
  ?j. j < m /\ first j /\ fixed j /\ !k. k < n /\ direct k ==> cover j k
Proof simp[cs_solve_def,csu_ready_round]
QED

(* Re-cutting may revoke entries, add chart identifications and permit new
   questions at once. The surviving evidence belongs to one and the same
   old callback. Separate witnesses for these three checks are insufficient. *)
Theorem csu_recut_iff:
  MEM 0 (cs_solve (csu_game m n (λj. first j /\ keep j) (λk. direct k \/ fresh k)
                         cover (λj. fixed j /\ stable j))) <=>
  ?j. j < m /\ MEM (SUC j) (cs_solve (csu_game m n first direct cover fixed)) /\
      fixed j /\ keep j /\ stable j /\ (!k. k < n /\ fresh k ==> cover j k)
Proof simp[csu_ready_iff] >> metis_tac[csu_await_iff]
QED

(* Donating consents to a pinned middle has an exact residual. Every
   authorized question it previously failed must receive its own consent. *)
Theorem csu_donation_iff:
  j < m ==>
  (MEM (SUC j) (cs_solve (csu_game m n first direct (λj k. cover j k \/ consent j k) fixed)) <=>
   first j /\ !k. k < n /\ direct k /\ ~cover j k ==> consent j k)
Proof simp[csu_await_iff] >> metis_tac[]
QED
