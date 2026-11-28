Theory chartSafetyFixpoint
Ancestors list rich_list pred_set pair option arithmetic

(* Fixed/equivariant resident actions have already passed the chart`s local
   filter. Each menu entry keeps its complete adversarial successor list. *)
Datatype:
  cs_node = CSLoss | CSGoal | CSEnv (num list) | CSAct ((num # num list) list)
End

Definition cs_guard_def:
  cs_guard (region:num list) successors <=> successors <> [] /\ EVERY (λj. MEM j region) successors
End

Definition cs_accept_def:
  cs_accept region CSLoss = F /\
  cs_accept region CSGoal = T /\
  cs_accept region (CSEnv xs) = cs_guard region xs /\
  cs_accept region (CSAct moves) = EXISTS (λmove. cs_guard region (SND move)) moves
End

Definition cs_step_def:
  cs_step arena region = FILTER (λi. cs_accept region (EL i arena)) (COUNT_LIST (LENGTH arena))
End

Theorem cs_step_member:
  MEM i (cs_step arena region) <=> i < LENGTH arena /\ cs_accept region (EL i arena)
Proof simp[cs_step_def,MEM_FILTER,MEM_COUNT_LIST] >> metis_tac[]
QED

Definition cs_round_def:
  cs_round arena 0 = COUNT_LIST (LENGTH arena) /\
  cs_round arena (SUC n) = cs_step arena (cs_round arena n)
End

Definition cs_solve_def:
  cs_solve arena = cs_round arena (LENGTH arena)
End

Definition cs_pick_def:
  cs_pick arena region i =
    case oEL i arena of
      SOME (CSAct moves) => FIND (λmove. cs_guard region (SND move)) moves
    | _ => NONE
End

Triviality cs_find_valid:
  !xs. (IS_SOME (FIND test xs) <=> EXISTS test xs) /\
       (!entry. FIND test xs = SOME entry ==> MEM entry xs /\ test entry)
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem cs_pick_winning:
  i < LENGTH arena /\ EL i arena = CSAct entries /\ cs_accept region (CSAct entries) ==>
    ?entry. cs_pick arena region i = SOME entry /\ MEM entry entries /\ cs_guard region (SND entry)
Proof
  simp[cs_pick_def,oEL_THM,cs_accept_def] >> strip_tac >> simp[] >>
  mp_tac (Q.ISPECL [`λmove:num # num list. cs_guard region (SND move)`,
                    `entries:(num # num list) list`] (Q.GEN `test` cs_find_valid)) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem cs_pick_safe:
  cs_pick arena region i = SOME (a,xs) ==>
    i < LENGTH arena /\ (?entries. EL i arena = CSAct entries /\ MEM (a,xs) entries) /\
    cs_guard region xs
Proof
  Cases_on `i < LENGTH arena` >> simp[cs_pick_def,oEL_THM] >>
  Cases_on `EL i arena` >> simp[] >> strip_tac >>
  rename1 `FIND _ moves = SOME (a,xs)` >>
  mp_tac (Q.ISPECL [`λmove:num # num list. cs_guard region (SND move)`,
                    `moves:(num # num list) list`] (Q.GEN `test` cs_find_valid)) >>
  simp[] >> metis_tac[SND]
QED

Theorem cs_accept_mono:
  set region SUBSET set larger /\ cs_accept region node ==> cs_accept larger node
Proof
  Cases_on `node` >> simp[cs_accept_def,cs_guard_def,SUBSET_DEF,EVERY_MEM,EXISTS_MEM] >>
  metis_tac[]
QED

Theorem cs_step_mono:
  set region SUBSET set larger ==> set (cs_step arena region) SUBSET set (cs_step arena larger)
Proof metis_tac[cs_step_member,cs_accept_mono,SUBSET_DEF]
QED

Triviality cs_step_ext:
  set a = set b ==> cs_step arena a = cs_step arena b
Proof
  strip_tac >> simp[cs_step_def,FILTER_EQ] >>
  metis_tac[cs_accept_mono,SUBSET_REFL]
QED

Theorem cs_down:
  !n. set (cs_round arena (SUC n)) SUBSET set (cs_round arena n)
Proof
  Induct >- simp[cs_round_def,SUBSET_DEF,cs_step_member,MEM_COUNT_LIST] >>
  metis_tac[cs_round_def,cs_step_mono]
QED

Theorem cs_round_mono:
  !n m i. m <= n /\ MEM i (cs_round arena n) ==> MEM i (cs_round arena m)
Proof
  Induct >- simp[] >> rpt strip_tac >> Cases_on `m = SUC n` >> gvs[] >>
  `m <= n` by decide_tac >>
  metis_tac[cs_down,SUBSET_DEF]
QED

Triviality cs_equal_next:
  set (cs_round arena (SUC n)) = set (cs_round arena n) ==>
  set (cs_round arena (SUC (SUC n))) = set (cs_round arena (SUC n))
Proof metis_tac[cs_step_ext,cs_round_def]
QED

(* Every non-stationary round spends at least one previously live vertex.
   Thus LENGTH arena rounds suffice even for arenas with cycles. *)
Triviality cs_progress:
  !n. set (cs_round arena (SUC n)) = set (cs_round arena n) \/
      CARD (set (cs_round arena n)) + n <= LENGTH arena
Proof
  Induct >- simp[cs_round_def,COUNT_LIST_COUNT] >>
  Cases_on `set (cs_round arena (SUC n)) = set (cs_round arena n)` >>
  fs[] >- metis_tac[cs_equal_next] >>
  `set (cs_round arena (SUC n)) PSUBSET set (cs_round arena n)` by simp[PSUBSET_DEF,cs_down] >>
  `CARD (set (cs_round arena (SUC n))) < CARD (set (cs_round arena n))` by
    metis_tac[CARD_PSUBSET,FINITE_LIST_TO_SET] >>
  DISJ2_TAC >> decide_tac
QED

Triviality cs_solve_sets:
  set (cs_step arena (cs_solve arena)) = set (cs_solve arena)
Proof
  mp_tac (Q.SPEC `LENGTH (arena:cs_node list)` cs_progress) >>
  simp[GSYM cs_solve_def,cs_round_def] >> strip_tac >> simp[] >>
  `CARD (set (cs_solve arena)) = 0` by decide_tac >>
  `set (cs_solve arena) = {}` by metis_tac[CARD_EQ_0,FINITE_LIST_TO_SET] >>
  qspecl_then [`LENGTH (arena:cs_node list)`] mp_tac cs_down >>
  simp[GSYM cs_solve_def,cs_round_def]
QED

Triviality cs_ordered_rounds:
  !n. FILTER (λi. MEM i (cs_round arena n)) (COUNT_LIST (LENGTH arena)) = cs_round arena n
Proof
  Cases >- simp[cs_round_def,FILTER_EQ_ID,EVERY_MEM] >>
  simp[cs_round_def,cs_step_member,cs_step_def,FILTER_EQ,MEM_FILTER,MEM_COUNT_LIST]
QED

Theorem cs_solve_fixed:
  cs_step arena (cs_solve arena) = cs_solve arena
Proof
  mp_tac (Q.SPEC `LENGTH (arena:cs_node list)` cs_ordered_rounds) >>
  mp_tac (Q.SPEC `SUC (LENGTH (arena:cs_node list))` cs_ordered_rounds) >>
  `(!i. MEM i (cs_step arena (cs_solve arena)) <=> MEM i (cs_solve arena))` by
    metis_tac[cs_solve_sets,EXTENSION] >>
  simp[GSYM cs_solve_def,cs_round_def]
QED

Theorem cs_solve_member:
  MEM i (cs_solve arena) <=> i < LENGTH arena /\ cs_accept (cs_solve arena) (EL i arena)
Proof metis_tac[cs_solve_fixed,cs_step_member]
QED

Theorem cs_postfixed_round:
  !n. set region SUBSET set (cs_step arena region) ==> set region SUBSET set (cs_round arena n)
Proof
  Induct >- (simp[cs_round_def,SUBSET_DEF,MEM_COUNT_LIST,cs_step_member] >> metis_tac[]) >>
  simp[cs_round_def] >> metis_tac[cs_step_mono,SUBSET_TRANS]
QED

Theorem cs_greatest:
  set region SUBSET set (cs_step arena region) ==> set region SUBSET set (cs_solve arena)
Proof simp[cs_solve_def,cs_postfixed_round]
QED

Theorem cs_closed_exact:
  MEM i (cs_solve arena) <=>
    ?region. MEM i region /\ !j. MEM j region ==> j < LENGTH arena /\ cs_accept region (EL j arena)
Proof
  eq_tac >> strip_tac >- (qexists_tac `cs_solve arena` >> metis_tac[cs_solve_member]) >>
  `set region SUBSET set (cs_step arena region)` by simp[SUBSET_DEF,cs_step_member] >>
  metis_tac[cs_greatest,SUBSET_DEF]
QED
