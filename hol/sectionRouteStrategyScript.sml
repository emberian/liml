Theory sectionRouteStrategy
Ancestors dependentCoordinateStrategy list rich_list option pair arithmetic

(* Different worlds may admit several ranks. A leaf commits to one answer
   shared by every remaining world. Instantiating answers with num option
   permits refusal exactly in the worlds where the caller declares it legal. *)
Datatype:
  srs_tree = SRSEmpty | SRSStop 'a | SRSAsk 'b srs_tree srs_tree
End

Definition srs_part_def:
  srs_part read key bit ws = FILTER (λw. read key w = bit) ws
End
Definition srs_split_def:
  srs_split read key ws <=>
    srs_part read key F ws <> [] /\ srs_part read key T ws <> []
End
Definition srs_terminal_def:
  srs_terminal legal answers ws =
    if NULL ws then SOME NONE
    else OPTION_MAP SOME (FIND (λa. EVERY (λw. legal w a) ws) answers)
End
Definition srs_close_def:
  srs_close NONE = SRSEmpty /\ srs_close (SOME a) = SRSStop a
End
Definition srs_join_def:
  srs_join key lo hi =
    OPTION_BIND lo (λl. OPTION_MAP (SRSAsk key l) hi)
End
Definition srs_try_def:
  srs_try solve read ws key =
    if srs_split read key ws then
      srs_join key (solve (srs_part read key F ws)) (solve (srs_part read key T ws))
    else NONE
End
Definition srs_solve_def:
  srs_solve 0 read legal keys answers ws = OPTION_MAP srs_close (srs_terminal legal answers ws) /\
  srs_solve (SUC d) read legal keys answers ws =
    case srs_terminal legal answers ws of SOME a => SOME (srs_close a) | NONE =>
      dcs_first (srs_try (srs_solve d read legal keys answers) read ws) keys
End

(* Execution charges one unit per actual read. Any query in the authorized
   list is executable, including ones whose answer was observed already. *)
Definition srs_run_def:
  srs_run 0 read keys w t =
    (case t of SRSEmpty => NONE | SRSStop a => SOME a | SRSAsk key l r => NONE) /\
  srs_run (SUC d) read keys w t =
    case t of SRSEmpty => NONE | SRSStop a => SOME a | SRSAsk key l r =>
      if MEM key keys then srs_run d read keys w (if read key w then r else l) else NONE
End
Definition srs_wins_def:
  srs_wins d read legal keys answers ws t <=>
    !w. MEM w ws ==> ?a. srs_run d read keys w t = SOME a /\ MEM a answers /\ legal w a
End

Theorem srs_part_mem[simp]:
  MEM w (srs_part read key b ws) <=> MEM w ws /\ read key w = b
Proof simp[srs_part_def,MEM_FILTER] >> metis_tac[]
QED

Triviality srs_find_iff:
  !xs. FIND P xs <> NONE <=> ?x. MEM x xs /\ P x
Proof Induct >> simp[FIND_thm] >> gen_tac >> Cases_on ‘P h’ >> simp[] >> metis_tac[]
QED

Theorem srs_terminal_iff:
  srs_terminal legal answers ws <> NONE <=>
  ws = [] \/ ?a. MEM a answers /\ EVERY (λw. legal w a) ws
Proof
  Cases_on ‘ws = []’ >> simp[srs_terminal_def,NULL_EQ,srs_find_iff]
QED

Triviality srs_find_sound:
  !as a. FIND P as = SOME a ==> MEM a as /\ P a
Proof Induct >> simp[FIND_thm] >> gen_tac >> Cases_on ‘P h’ >> simp[] >> metis_tac[]
QED

Triviality srs_join_iff[simp]:
  srs_join k l r <> NONE <=> l <> NONE /\ r <> NONE
Proof Cases_on ‘l’ >> Cases_on ‘r’ >> simp[srs_join_def]
QED

Triviality srs_try_iff[simp]:
  srs_try solve read ws k <> NONE <=> srs_split read k ws /\
    solve (srs_part read k F ws) <> NONE /\ solve (srs_part read k T ws) <> NONE
Proof Cases_on ‘srs_split read k ws’ >> simp[srs_try_def]
QED

Theorem srs_solve_step:
  srs_solve (SUC d) read legal keys answers ws <> NONE <=>
  srs_terminal legal answers ws <> NONE \/
  ?k. MEM k keys /\ srs_split read k ws /\
      srs_solve d read legal keys answers (srs_part read k F ws) <> NONE /\
      srs_solve d read legal keys answers (srs_part read k T ws) <> NONE
Proof
  Cases_on ‘srs_terminal legal answers ws’ >> simp[srs_solve_def,dcs_first_possible,srs_try_iff]
QED

Theorem srs_run_leaf[simp]:
  srs_run d read keys w SRSEmpty = NONE /\ srs_run d read keys w (SRSStop a) = SOME a
Proof Cases_on ‘d’ >> simp[srs_run_def]
QED
Theorem srs_wins_stop:
  srs_wins d read legal keys answers ws (SRSStop a) <=>
  ws = [] \/ MEM a answers /\ EVERY (λw. legal w a) ws
Proof Cases_on ‘ws’ >> simp[srs_wins_def,EVERY_MEM] >> metis_tac[]
QED
Theorem srs_wins_ask:
  srs_wins (SUC d) read legal keys answers ws (SRSAsk k l r) <=>
  ws = [] \/ MEM k keys /\
    srs_wins d read legal keys answers (srs_part read k F ws) l /\
    srs_wins d read legal keys answers (srs_part read k T ws) r
Proof
  Cases_on ‘MEM k keys’ >> simp[srs_wins_def,srs_run_def] >>
  Cases_on ‘ws = []’ >> gvs[] >- metis_tac[COND_CLAUSES] >> Cases_on ‘ws’ >> gvs[] >> metis_tac[]
QED

Triviality srs_terminal_sound:
  srs_terminal legal answers ws = SOME t ==> srs_wins d read legal keys answers ws (srs_close t)
Proof
  Cases_on ‘ws = []’ >- simp[srs_terminal_def,srs_wins_def] >>
  Cases_on ‘FIND (λa. EVERY (λw. legal w a) ws) answers’ >>
  simp[srs_terminal_def,NULL_EQ] >> strip_tac >> gvs[srs_close_def,srs_wins_stop] >>
  pop_assum (fn th => mp_tac (MATCH_MP srs_find_sound (GSYM th)) >> rewrite_tac[GSYM th]) >>
  simp[srs_close_def,srs_wins_stop]
QED

Theorem srs_solve_sound:
  !d ws t. srs_solve d read legal keys answers ws = SOME t ==>
    srs_wins d read legal keys answers ws t
Proof
  Induct >- (simp[srs_solve_def,OPTION_MAP_EQ_SOME] >> metis_tac[srs_terminal_sound]) >>
  rpt gen_tac >> Cases_on ‘srs_terminal legal answers ws’ >> simp[srs_solve_def]
  >- (disch_then (strip_assume_tac o MATCH_MP dcs_first_some) >>
      fs[srs_try_def,srs_join_def,AllCaseEqs(),OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
      gvs[srs_wins_ask] >> metis_tac[]) >>
  metis_tac[srs_terminal_sound]
QED

Theorem srs_solve_mono:
  !d ws. srs_solve d read legal keys answers ws <> NONE ==>
         srs_solve (SUC d) read legal keys answers ws <> NONE
Proof
  Induct >- simp[CONJUNCT1 srs_solve_def,srs_solve_step] >>
  once_rewrite_tac[srs_solve_step] >> metis_tac[]
QED

Triviality srs_nonsplit:
  ~srs_split read k ws ==> srs_part read k F ws = ws \/ srs_part read k T ws = ws
Proof
  simp[srs_split_def,srs_part_def,FILTER_EQ_NIL,FILTER_EQ_ID,EVERY_MEM] >> metis_tac[]
QED

Theorem srs_solve_complete:
  !d ws t. srs_wins d read legal keys answers ws t ==>
            srs_solve d read legal keys answers ws <> NONE
Proof
  Induct
  >- (rpt gen_tac >> Cases_on ‘t’ >>
      simp[srs_wins_def,srs_solve_def,srs_run_def,srs_terminal_iff,EVERY_MEM] >>
      Cases_on ‘ws’ >> simp[EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> simp[srs_solve_step] >>
  Cases_on ‘srs_terminal legal answers ws <> NONE’ >> simp[] >>
  ‘ws <> []’ by metis_tac[srs_terminal_iff] >>
  Cases_on ‘t’
  >- (fs[srs_wins_def] >> Cases_on ‘ws’ >> fs[] >> metis_tac[])
  >- metis_tac[srs_wins_stop,srs_terminal_iff] >>
  fs[srs_wins_ask] >> Cases_on ‘srs_split read b ws’
  >- metis_tac[] >>
  metis_tac[srs_nonsplit,srs_solve_mono,srs_solve_step]
QED

Theorem srs_bounded_exact:
  srs_solve d read legal keys answers ws <> NONE <=>
  ?t. srs_wins d read legal keys answers ws t
Proof metis_tac[srs_solve_sound,srs_solve_complete,option_CASES]
QED

Theorem srs_fuel_weaken:
  d <= h /\ srs_solve d read legal keys answers ws <> NONE ==>
  srs_solve h read legal keys answers ws <> NONE
Proof rw[LESS_EQ_EXISTS] >> Induct_on ‘p’ >> simp[ADD_CLAUSES,srs_solve_mono]
QED

Triviality srs_strict:
  srs_split read k ws ==> LENGTH (srs_part read k b ws) < LENGTH ws
Proof Cases_on ‘b’ >> simp[srs_split_def,srs_part_def,FILTER_EQ_NIL,EVERY_MEM] >>
  strip_tac >> irule LENGTH_FILTER_LESS >> simp[EXISTS_MEM] >> metis_tac[]
QED

(* Every useful read removes at least one live world. This finite cap is
   complete even when a competitor spends time on already known answers. *)
Theorem srs_cap_complete:
  !d ws. srs_solve d read legal keys answers ws <> NONE ==>
         srs_solve (LENGTH ws) read legal keys answers ws <> NONE
Proof
  Induct >- metis_tac[srs_fuel_weaken,ZERO_LESS_EQ] >>
  gen_tac >> strip_tac >> Cases_on ‘srs_terminal legal answers ws <> NONE’
  >- (‘srs_solve 0 read legal keys answers ws <> NONE’ by simp[srs_solve_def] >>
      metis_tac[srs_fuel_weaken,ZERO_LESS_EQ]) >>
  fs[srs_solve_step] >> Cases_on ‘ws’ >- gvs[srs_terminal_def] >>
  simp[srs_solve_step] >> qexists_tac ‘k’ >> simp[] >>
  ‘!b. LENGTH (srs_part read k b (h::t)) <= LENGTH t’
    by (gen_tac >> drule srs_strict >> disch_then (qspec_then ‘b’ mp_tac) >> simp[]) >>
  metis_tac[srs_fuel_weaken]
QED

Definition srs_first_depth_def:
  srs_first_depth 0 attempt = OPTION_MAP (λt. (0n,t)) (attempt 0) /\
  srs_first_depth (SUC d) attempt =
    case srs_first_depth d attempt of SOME p => SOME p | NONE =>
      OPTION_MAP (λt. (SUC d,t)) (attempt (SUC d))
End

Triviality srs_le_step:
  (j <= SUC d <=> j <= d \/ j = SUC d) /\ (j < SUC d <=> j <= d)
Proof decide_tac
QED

Triviality srs_first_none:
  !d. srs_first_depth d f = NONE <=> !j. j <= d ==> f j = NONE
Proof Induct >> simp[srs_first_depth_def] >>
  Cases_on ‘srs_first_depth d f’ >> simp[] >> gvs[] >> metis_tac[srs_le_step,LESS_EQ_REFL]
QED

Triviality srs_first_exact:
  !d k t. srs_first_depth d f = SOME (k,t) <=>
          k <= d /\ f k = SOME t /\ !j. j < k ==> f j = NONE
Proof
  Induct >- (rpt gen_tac >> Cases_on ‘k = 0’ >> simp[srs_first_depth_def,OPTION_MAP_EQ_SOME]) >>
  rpt gen_tac >> Cases_on ‘srs_first_depth d f’
  >- (‘!j. j <= d ==> f j = NONE’ by metis_tac[srs_first_none] >>
      Cases_on ‘k = SUC d’
      >- (gvs[srs_first_depth_def,OPTION_MAP_EQ_SOME] >> metis_tac[srs_le_step]) >>
      Cases_on ‘k <= d’ >- (‘f k = NONE’ by metis_tac[] >>
                              simp[srs_first_depth_def,OPTION_MAP_EQ_SOME]) >>
      ‘~(k <= SUC d)’ by decide_tac >> simp[srs_first_depth_def,OPTION_MAP_EQ_SOME]) >>
  PairCases_on ‘x’ >>
  ‘x0 <= d /\ f x0 = SOME x1’ by metis_tac[] >>
  Cases_on ‘k <= d’
  >- (‘k <= SUC d’ by decide_tac >>
      qpat_x_assum ‘!k t. _’ (qspecl_then [‘k’,‘t’] mp_tac) >>
      simp[srs_first_depth_def]) >>
  ‘x0 < k /\ x0 <> k’ by decide_tac >> simp[srs_first_depth_def] >>
  metis_tac[NOT_SOME_NONE]
QED

Definition srs_best_def:
  srs_best read legal keys answers ws =
    srs_first_depth (LENGTH ws) (λd. srs_solve d read legal keys answers ws)
End

Theorem srs_best_exact:
  srs_best read legal keys answers ws = SOME (d,t) <=>
  srs_solve d read legal keys answers ws = SOME t /\
  !j. j < d ==> ~?other. srs_wins j read legal keys answers ws other
Proof
  simp[srs_best_def,srs_first_exact,GSYM srs_bounded_exact] >>
  metis_tac[srs_cap_complete,srs_bounded_exact,NOT_SOME_NONE,NOT_LESS_EQUAL]
QED

Theorem srs_best_sound:
  srs_best read legal keys answers ws = SOME (d,t) ==>
  srs_wins d read legal keys answers ws t /\
  !j other. srs_wins j read legal keys answers ws other ==> d <= j
Proof simp[srs_best_exact] >> metis_tac[srs_solve_sound,NOT_LESS_EQUAL]
QED

Theorem srs_best_none:
  srs_best read legal keys answers ws = NONE <=>
  ~?d t. srs_wins d read legal keys answers ws t
Proof simp[srs_best_def,srs_first_none] >>
  metis_tac[srs_bounded_exact,srs_cap_complete,LESS_EQ_REFL]
QED

Theorem srs_empty_domain[simp]:
  srs_best read legal keys answers [] = SOME (0,SRSEmpty)
Proof simp[srs_best_def,srs_first_depth_def,srs_solve_def,srs_terminal_def,srs_close_def]
QED

(* A finite prefix of the optimal-depth table is equivalent to the usual
   minimax recurrence. The maximum counts the more expensive disclosure
   branch; the existential over authorized keys takes the least such cost. *)
Definition srs_cost_def:
  srs_cost read legal keys answers ws = OPTION_MAP FST (srs_best read legal keys answers ws)
End

Theorem srs_cost_within:
  (?n. srs_cost read legal keys answers ws = SOME n /\ n <= d) <=>
  srs_solve d read legal keys answers ws <> NONE
Proof
  Cases_on ‘srs_best read legal keys answers ws’ >> simp[srs_cost_def]
  >- metis_tac[srs_best_none,srs_bounded_exact] >>
  PairCases_on ‘x’ >> simp[] >>
  metis_tac[srs_best_exact,srs_fuel_weaken,srs_bounded_exact,NOT_SOME_NONE,NOT_LESS_EQUAL]
QED

Theorem srs_minimax_step:
  srs_terminal legal answers ws = NONE ==>
  ((?n. srs_cost read legal keys answers ws = SOME n /\ n <= SUC d) <=>
    ?k a b. MEM k keys /\ srs_split read k ws /\
       srs_cost read legal keys answers (srs_part read k F ws) = SOME a /\
       srs_cost read legal keys answers (srs_part read k T ws) = SOME b /\ MAX a b <= d)
Proof
  strip_tac >> once_rewrite_tac[srs_cost_within] >> once_rewrite_tac[srs_solve_step] >>
  asm_rewrite_tac[] >> simp[GSYM srs_cost_within,MAX_LE] >> metis_tac[]
QED

(* Expose the actual calls on a compatible world, including redundant
   questions in a competing tree. No costs are assigned to unrealized arms. *)
Definition srs_walk_def:
  srs_walk read w SRSEmpty = ([],NONE) /\
  srs_walk read w (SRSStop a) = ([],SOME a) /\
  srs_walk read w (SRSAsk k l r) =
    let out = if read k w then srs_walk read w r else srs_walk read w l
    in (k::FST out,SND out)
End

Theorem srs_run_walk:
  !t d. srs_run d read keys w t =
        if LENGTH (FST (srs_walk read w t)) <= d /\
           EVERY (λk. MEM k keys) (FST (srs_walk read w t)) then SND (srs_walk read w t) else NONE
Proof
  Induct >> simp[srs_walk_def] >> rpt gen_tac >>
  Cases_on ‘d’ >> Cases_on ‘read b w’ >> simp[srs_walk_def,srs_run_def,LET_THM] >> metis_tac[]
QED

Theorem srs_wins_paths:
  srs_wins d read legal keys answers ws t <=>
  !w. MEM w ws ==>
      LENGTH (FST (srs_walk read w t)) <= d /\
      EVERY (λk. MEM k keys) (FST (srs_walk read w t)) /\
      ?a. SND (srs_walk read w t) = SOME a /\ MEM a answers /\ legal w a
Proof simp[srs_wins_def,srs_run_walk] >> metis_tac[]
QED

Theorem srs_worst_world:
  ws <> [] /\ srs_best read legal keys answers ws = SOME (d,t) ==>
  ?w. MEM w ws /\ LENGTH (FST (srs_walk read w t)) = d
Proof
  strip_tac >> drule srs_best_sound >> strip_tac >>
  ‘!w. MEM w ws ==> LENGTH (FST (srs_walk read w t)) <= d’ by metis_tac[srs_wins_paths] >>
  CCONTR_TAC >> fs[] >> Cases_on ‘d’
  >- (Cases_on ‘ws’ >> gvs[] >> metis_tac[LESS_EQ_0]) >>
  ‘srs_wins n read legal keys answers ws t’ by
    (fs[srs_wins_paths] >> metis_tac[DECIDE “j <= SUC n /\ j <> SUC n ==> j <= n”]) >>
  metis_tac[DECIDE “~(SUC n <= n)”]
QED
val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteStrategy");
