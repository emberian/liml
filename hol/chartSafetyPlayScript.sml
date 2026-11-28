Theory chartSafetyPlay
Ancestors chartSafetyFixpoint list rich_list option pair pred_set arithmetic

(* The controller selects a whole offered entry. Its label alone need not
   distinguish entries. Once chosen, every listed successor is possible.
   Histories store predecessors newest first, with current position separate. *)
Definition cs_node_moves_def:
  cs_node_moves i choice CSLoss = [] /\
  cs_node_moves i choice CSGoal = [i] /\
  cs_node_moves i choice (CSEnv xs) = xs /\
  cs_node_moves i choice (CSAct entries) =
    case choice of
      NONE => []
    | SOME e => if MEM e entries then SND e else []
End

Definition cs_moves_def:
  cs_moves arena pol (past:num list) i =
    if i < LENGTH arena then cs_node_moves i (pol past i) (EL i arena)
    else []
End

Inductive cs_prefix:
  cs_prefix arena pol root [] root /\
  (!past i j. cs_prefix arena pol root past i /\ MEM j (cs_moves arena pol past i)
              ==> cs_prefix arena pol root (i::past) j)
End

Definition cs_live_def:
  cs_live arena pol root <=>
    !past i. cs_prefix arena pol root past i ==> cs_moves arena pol past i <> []
End

Theorem cs_live_prefix_safe:
  cs_live arena pol root /\ cs_prefix arena pol root past i ==>
  i < LENGTH arena /\ EL i arena <> CSLoss /\ ?j. MEM j (cs_moves arena pol past i)
Proof
  strip_tac >>
  `cs_moves arena pol past i <> []` by metis_tac[cs_live_def] >>
  `i < LENGTH arena` by (CCONTR_TAC >> fs[cs_moves_def]) >>
  simp[] >> conj_tac
  >- (strip_tac >> fs[cs_moves_def,cs_node_moves_def])
  >> Cases_on `cs_moves arena pol past i` >> fs[] >> metis_tac[]
QED

Definition cs_positional_def:
  cs_positional arena (past:num list) i = cs_pick arena (cs_solve arena) i
End

Triviality cs_act_pick_closed:
  i < LENGTH arena /\ EL i arena = CSAct entries /\ cs_accept region (CSAct entries) ==>
  cs_guard region (cs_node_moves i (cs_pick arena region i) (CSAct entries))
Proof
  strip_tac >> drule_all cs_pick_winning >> strip_tac >> simp[cs_node_moves_def]
QED

Theorem cs_positional_closed:
  MEM i (cs_solve arena) ==>
  cs_guard (cs_solve arena) (cs_moves arena (cs_positional arena) past i)
Proof
  strip_tac >>
  `i < LENGTH arena /\ cs_accept (cs_solve arena) (EL i arena)`
    by metis_tac[cs_solve_member] >>
  simp[cs_moves_def,cs_positional_def] >> Cases_on `EL i arena` >>
  TRY (irule cs_act_pick_closed >> simp[] >> NO_TAC) >>
  fs[cs_accept_def,cs_node_moves_def,cs_guard_def]
QED

Triviality cs_positional_next:
  MEM i (cs_solve arena) /\ MEM j (cs_moves arena (cs_positional arena) past i) ==>
  MEM j (cs_solve arena)
Proof
  strip_tac >>
  `cs_guard (cs_solve arena) (cs_moves arena (cs_positional arena) past i)`
    by simp[cs_positional_closed] >>
  fs[cs_guard_def,EVERY_MEM]
QED

Theorem cs_positional_history:
  MEM root (cs_solve arena) ==>
  !past i. cs_prefix arena (cs_positional arena) root past i ==>
           EVERY (λj. MEM j (cs_solve arena)) (i::past)
Proof
  strip_tac >> ho_match_mp_tac cs_prefix_ind >> simp[] >>
  metis_tac[cs_positional_next]
QED

Theorem cs_positional_prefix:
  MEM root (cs_solve arena) /\ cs_prefix arena (cs_positional arena) root past i ==>
  MEM i (cs_solve arena)
Proof
  strip_tac >>
  `EVERY (λj. MEM j (cs_solve arena)) (i::past)`
    by metis_tac[cs_positional_history] >>
  fs[]
QED

Theorem cs_positional_live:
  MEM root (cs_solve arena) ==> cs_live arena (cs_positional arena) root
Proof
  rw[cs_live_def] >> metis_tac[cs_positional_prefix,cs_positional_closed,cs_guard_def]
QED

(* A history-dependent policy may choose different entries on different visits
   to the same position. Project its reachable histories to a finite invariant.
   One reachable visit witnesses an entry, and every successor extends that visit. *)
Definition cs_reached_def:
  cs_reached arena pol root =
    FILTER (λi. ?past. cs_prefix arena pol root past i) (COUNT_LIST (LENGTH arena))
End

Theorem cs_reached_member:
  MEM i (cs_reached arena pol root) <=>
  i < LENGTH arena /\ ?past. cs_prefix arena pol root past i
Proof simp[cs_reached_def,MEM_FILTER,MEM_COUNT_LIST] >> metis_tac[]
QED

Theorem cs_live_prefix_closed:
  cs_live arena pol root /\ cs_prefix arena pol root past i ==>
  cs_guard (cs_reached arena pol root) (cs_moves arena pol past i)
Proof
  rw[cs_guard_def,EVERY_MEM,cs_reached_member] >>
  metis_tac[cs_prefix_rules,cs_live_prefix_safe,cs_live_def]
QED

Triviality cs_node_moves_accept:
  cs_guard region (cs_node_moves i choice node) ==> cs_accept region node
Proof
  Cases_on `node` >> simp[cs_node_moves_def,cs_accept_def,cs_guard_def] >>
  Cases_on `choice` >> simp[cs_guard_def] >> rw[] >> gvs[cs_guard_def,EXISTS_MEM] >>
  metis_tac[]
QED

Theorem cs_live_reached_postfixed:
  cs_live arena pol root ==>
  set (cs_reached arena pol root) SUBSET set (cs_step arena (cs_reached arena pol root))
Proof
  rw[SUBSET_DEF,cs_step_member] >>
  fs[cs_reached_member] >>
  metis_tac[cs_live_prefix_closed,cs_moves_def,cs_node_moves_accept]
QED

Theorem cs_history_policy_complete:
  cs_live arena pol root ==> MEM root (cs_solve arena)
Proof
  strip_tac >>
  `cs_prefix arena pol root [] root` by metis_tac[cs_prefix_rules] >>
  `MEM root (cs_reached arena pol root)`
    by metis_tac[cs_reached_member,cs_live_prefix_safe] >>
  metis_tac[cs_live_reached_postfixed,cs_greatest,SUBSET_DEF]
QED

Theorem cs_play_synthesis_exact:
  (MEM root (cs_solve arena) <=> ?pol. cs_live arena pol root) /\
  (MEM root (cs_solve arena) <=> cs_live arena (cs_positional arena) root)
Proof metis_tac[cs_history_policy_complete,cs_positional_live]
QED

Theorem cs_losing_policy_prefix:
  ~MEM root (cs_solve arena) <=>
  !pol. ?past i. cs_prefix arena pol root past i /\ cs_moves arena pol past i = []
Proof metis_tac[cs_play_synthesis_exact,cs_live_def]
QED

(* The stream starts at the current vertex; its inherited history is stored
   in reverse order, exactly as for finite prefixes and the controller. *)
Definition cs_past_def:
  cs_past past (visit:num -> num) 0 = past /\
  cs_past past visit (SUC n) = visit n :: cs_past past visit n
End

Definition cs_infinite_def:
  cs_infinite arena pol past i visit <=>
    visit 0 = i /\
    !n. MEM (visit (SUC n)) (cs_moves arena pol (cs_past past visit n) (visit n))
End

Theorem cs_infinite_prefix:
  cs_prefix arena pol root past i /\ cs_infinite arena pol past i visit ==>
  !n. cs_prefix arena pol root (cs_past past visit n) (visit n)
Proof
  rewrite_tac[cs_infinite_def] >> strip_tac >> Induct >> simp[cs_past_def] >>
  metis_tac[cs_prefix_rules]
QED

(* Choose the first available successor to exhibit one continuation. The
   definition is total; liveness guarantees the head exists along this run. *)
Definition cs_follow_def:
  cs_follow arena pol past i 0 = (past,i) /\
  cs_follow arena pol past i (SUC n) =
    let (h,j) = cs_follow arena pol past i n in
      (j::h,HD (cs_moves arena pol h j))
End

Triviality cs_follow_step:
  cs_follow arena pol past i (SUC n) =
    (SND (cs_follow arena pol past i n) :: FST (cs_follow arena pol past i n),
     HD (cs_moves arena pol (FST (cs_follow arena pol past i n))
                            (SND (cs_follow arena pol past i n))))
Proof
  simp[Once cs_follow_def] >>
  Cases_on `cs_follow arena pol past i n` >> simp[]
QED

Triviality cs_follow_past:
  !n. cs_past past (\k. SND (cs_follow arena pol past i k)) n =
      FST (cs_follow arena pol past i n)
Proof
  Induct >> simp[cs_past_def,cs_follow_step,CONJUNCT1 cs_follow_def]
QED

Triviality cs_first_move:
  !xs:num list. xs <> [] ==> MEM (HD xs) xs
Proof Cases >> simp[]
QED

Triviality cs_follow_reachable:
  cs_live arena pol root /\ cs_prefix arena pol root past i ==>
  !n. cs_prefix arena pol root (FST (cs_follow arena pol past i n))
                               (SND (cs_follow arena pol past i n))
Proof
  strip_tac >> Induct >> simp[CONJUNCT1 cs_follow_def,cs_follow_step] >>
  metis_tac[cs_prefix_rules,cs_first_move,cs_live_def]
QED

Theorem cs_infinite_extension:
  cs_live arena pol root /\ cs_prefix arena pol root past i ==>
  cs_infinite arena pol past i (\k. SND (cs_follow arena pol past i k))
Proof
  strip_tac >> simp[cs_infinite_def,CONJUNCT1 cs_follow_def,cs_follow_past,cs_follow_step] >>
  metis_tac[cs_follow_reachable,cs_first_move,cs_live_def]
QED

Theorem cs_live_iff_infinite_extensions:
  cs_live arena pol root <=>
  !past i. cs_prefix arena pol root past i ==>
           ?visit. cs_infinite arena pol past i visit
Proof
  eq_tac >- metis_tac[cs_infinite_extension] >>
  rw[cs_live_def] >>
  first_x_assum drule >> strip_tac >>
  fs[cs_infinite_def] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[cs_past_def] >>
  metis_tac[MEM]
QED

Theorem cs_positional_stream_safe:
  MEM root (cs_solve arena) /\ cs_prefix arena (cs_positional arena) root past i /\
  cs_infinite arena (cs_positional arena) past i visit ==>
  !n. MEM (visit n) (cs_solve arena) /\ visit n < LENGTH arena /\ EL (visit n) arena <> CSLoss
Proof
  metis_tac[cs_infinite_prefix,cs_positional_prefix,cs_positional_live,cs_live_prefix_safe]
QED
