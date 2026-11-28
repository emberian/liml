Theory commonWitnessMapDebt
Ancestors commonWitnessTableMap commonWitnessOptionMap receiptCells commonWitness list rich_list option pair pred_set

(* The plan is ordered by destination occurrences. A supplied row names an
   eligible source occurrence and maps every selectable source position.
   A hole asks for a new membership proof at that destination occurrence. *)
Definition cwd_valid_def:
  (cwd_valid eligible (src:(num # num list) list) [] [] <=> T) /\
  (cwd_valid eligible src [] (r::rs) <=> F) /\
  (cwd_valid eligible src (d::ds) [] <=> F) /\
  (cwd_valid eligible src (NONE::ds) (r::rs) <=> cwd_valid eligible src ds rs) /\
  (cwd_valid eligible src (SOME (i,js)::ds) (r::rs) <=>
     i < LENGTH src /\ eligible i r /\
     cwm_valid (SND (EL i src)) (SND r) js /\ cwd_valid eligible src ds rs)
End

Definition cwd_debt_def:
  (cwd_debt [] rows = []) /\
  (cwd_debt (d::ds) [] = []) /\
  (cwd_debt (NONE::ds) (r::rs) = r::cwd_debt ds rs) /\
  (cwd_debt (SOME d::ds) (r::rs) = cwd_debt ds rs)
End

(* Neither underflow nor surplus positions are silently consumed. The old
   picks may address later duplicate options: applying js preserves them. *)
Definition cwd_merge_def:
  (cwd_merge ks [] fresh = if fresh = [] then SOME [] else NONE) /\
  (cwd_merge ks (SOME (i,js)::ds) fresh =
     OPTION_MAP (CONS (EL (EL i ks) js)) (cwd_merge ks ds fresh)) /\
  (cwd_merge ks (NONE::ds) [] = NONE) /\
  (cwd_merge ks (NONE::ds) (j::fresh) =
     OPTION_MAP (CONS j) (cwd_merge ks ds fresh))
End

Theorem cwd_mapped_pick:
  valid_picks w ks src /\ i < LENGTH src /\ cwm_valid (SND (EL i src)) ys js ==>
  EL (EL i ks) js < LENGTH ys /\ EL (EL (EL i ks) js) ys = w
Proof simp[cwt_picks_exact] >> metis_tac[cwm_step]
QED

Triviality cwd_cons_valid:
  (?out. OPTION_MAP (CONS j) v = SOME out /\ valid_picks w out (r::rs)) <=>
  j < LENGTH (SND r) /\ EL j (SND r) = w /\ ?rest. v = SOME rest /\ valid_picks w rest rs
Proof Cases_on `v` >> simp[valid_picks_def]
QED

Theorem cwd_delta:
  !ds dst fresh. cwd_valid eligible src ds dst /\ valid_picks w ks src ==>
    ((?out. cwd_merge ks ds fresh = SOME out /\ valid_picks w out dst) <=>
     valid_picks w fresh (cwd_debt ds dst))
Proof
  Induct
  >- (Cases >> Cases_on `fresh` >> simp[cwd_valid_def,cwd_merge_def,cwd_debt_def,valid_picks_def]) >>
  Cases >> Cases_on `dst` >> simp[cwd_valid_def]
  >- (Cases_on `fresh` >> pure_rewrite_tac[cwd_merge_def,cwd_debt_def,cwd_cons_valid] >>
      simp[valid_picks_def] >> metis_tac[]) >>
  PairCases_on `x` >> pure_rewrite_tac[cwd_merge_def,cwd_valid_def,cwd_debt_def,cwd_cons_valid] >>
  metis_tac[cwd_mapped_pick]
QED

(* The residual can also be discharged constructively by looking for the
   fixed candidate only in the uncovered rows. A vanished class is still
   rejected by the independent inhabited-class premise of replay_frame. *)
Definition cwd_find_def:
  (cwd_find w ([]:(num # num list) list) = SOME []) /\
  (cwd_find w (r::rs) = OPTION_BIND (INDEX_OF w (SND r))
     (λi. OPTION_MAP (CONS i) (cwd_find w rs)))
End

Theorem cwd_find_sound:
  !rows out. cwd_find w rows = SOME out ==> valid_picks w out rows
Proof
  Induct >> simp[cwd_find_def,valid_picks_def] >> rpt gen_tac >>
  Cases_on `INDEX_OF w (SND h)` >> Cases_on `cwd_find w rows` >>
  simp[cwd_find_def,valid_picks_def,INDEX_OF_eq_SOME] >> gvs[INDEX_OF_eq_SOME]
QED

Theorem cwd_find_exists:
  !rows. IS_SOME (cwd_find w rows) <=> common_value rows w
Proof
  Induct >> simp[cwd_find_def,common_value_def] >> gen_tac >>
  Cases_on `INDEX_OF w (SND h)` >> Cases_on `cwd_find w rows` >>
  gvs[INDEX_OF_eq_NONE,INDEX_OF_eq_SOME,common_value_def] >> metis_tac[MEM_EL]
QED

Triviality cwd_cons_common:
  common_value (r::rs) w <=> MEM w (SND r) /\ common_value rs w
Proof simp[common_value_def]
QED

Triviality cwd_map_member:
  common_value src w /\ i < LENGTH src /\ cwm_valid (SND (EL i src)) ys js ==> MEM w ys
Proof
  rw[common_value_def,EVERY_MEM] >>
  first_x_assum (qspec_then `EL i src` mp_tac) >>
  simp[EL_MEM] >> metis_tac[cwm_member]
QED

Theorem cwd_uniform_residual:
  !ds dst. cwd_valid eligible src ds dst /\ common_value src w ==>
    (common_value dst w <=> common_value (cwd_debt ds dst) w)
Proof
  Induct >- (Cases >> simp[cwd_valid_def,cwd_debt_def]) >>
  Cases >> Cases_on `dst` >> simp[cwd_valid_def]
  >- (pure_rewrite_tac[cwd_debt_def,cwd_cons_common] >> metis_tac[]) >>
  PairCases_on `x` >> pure_rewrite_tac[cwd_valid_def,cwd_debt_def,cwd_cons_common] >>
  metis_tac[cwd_map_member]
QED

Theorem cwd_current:
  cwd_valid eligible src ds dst /\ valid_picks w ks src ==>
  ((common_decision scope scope dst w = 0) <=>
    dst <> [] /\ IS_SOME (cwd_find w (cwd_debt ds dst)))
Proof
  strip_tac >>
  `common_value src w` by metis_tac[valid_picks_sound] >>
  drule_all cwd_uniform_residual >> strip_tac >>
  Cases_on `dst = []` >> Cases_on `common_value dst w` >>
  fs[cwd_find_exists,common_decision_def]
QED

Theorem cwd_replay_exact:
  cwd_valid eligible src ds dst /\ valid_picks w ks src ==>
  ((?out. cwd_merge ks ds fresh = SOME out /\ replay_frame (scope,dst) w (FrameLeaf recorded out)) <=>
     scope = recorded /\ dst <> [] /\ valid_picks w fresh (cwd_debt ds dst))
Proof simp[replay_frame_def] >> metis_tac[cwd_delta]
QED

Theorem cwd_construct_current:
  cwd_valid eligible src ds dst /\ valid_picks w ks src ==>
  ((common_decision scope scope dst w = 0) <=>
    ?fresh out. cwd_find w (cwd_debt ds dst) = SOME fresh /\
      cwd_merge ks ds fresh = SOME out /\ replay_frame (scope,dst) w (FrameLeaf scope out))
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (drule_all cwd_current >> simp[IS_SOME_EXISTS] >>
      metis_tac[cwd_find_sound,cwd_replay_exact]) >>
  metis_tac[replay_frame_sound]
QED

Theorem cwd_vanished:
  cwd_find w (cwd_debt [] []) = SOME [] /\
  common_decision scope scope [] w = 2 /\
  ~replay_frame (scope,[]) w (FrameLeaf scope [])
Proof simp[cwd_find_def,cwd_debt_def,common_decision_def,replay_frame_def]
QED

(* The changed second row lost 8, so no map from all old positions exists.
   The surviving candidate 7 has its own local proof. The first row uses
   the last duplicate 7 through its authored map; first-match search of
   the entire destination would have discarded that choice. *)
Theorem cwd_partial_example:
  let src = [(4,[7;7;8])] ; dst = [(9,[8;7;7]);(9,[7])] ;
      ds = [SOME (0,[1;2;0]);NONE] in
  cwd_valid (λi row. i = 0 /\ FST row = 9) src ds dst /\
  (!js. ~cwm_valid [7;7;8] [7] js) /\
  cwd_debt ds dst = [(9,[7])] /\ cwd_find 7 (cwd_debt ds dst) = SOME [0] /\
  cwd_merge [1] ds [0] = SOME [2;0] /\ valid_picks 7 [2;0] dst /\
  common_decision scope scope dst 7 = 0 /\ common_decision scope scope dst 8 = 3
Proof
  `cwm_valid [7;7;8] [8;7;7] [1;2;0]` by
    (simp[cwm_valid_def] >> rpt strip_tac >>
     `i = 0 \/ i = 1 \/ i = 2` by decide_tac >> gvs[]) >>
  `!js. ~cwm_valid [7;7;8] [7] js` by
    (rpt strip_tac >> drule cwm_member >> disch_then (qspec_then `8` mp_tac) >> simp[]) >>
  fs[] >> simp[LET_THM,cwd_valid_def] >> EVAL_TAC
QED

(* Infer a maximal reusable plan, respecting donor eligibility. An option set
   inclusion discharges the row for any candidate. A missing structural map
   may still be repairable for the particular candidate in the caller. *)
Definition cwd_usable_def:
  cwd_usable eligible src row i <=>
    i < LENGTH src /\ eligible i row /\ EVERY (λv. MEM v (SND row)) (SND (EL i src))
End

Definition cwd_choose_def:
  (cwd_choose eligible src row [] = NONE) /\
  (cwd_choose eligible src row (i::is) =
     if cwd_usable eligible src row i then SOME (i,cwm_first (SND (EL i src)) (SND row))
     else cwd_choose eligible src row is)
End

Definition cwd_suggest_def:
  cwd_suggest eligible src dst =
     MAP (λr. cwd_choose eligible src r (COUNT_LIST (LENGTH src))) dst
End

Theorem cwd_choose_none:
  !is. cwd_choose eligible src row is = NONE <=> !i. MEM i is ==> ~cwd_usable eligible src row i
Proof
  Induct >> simp[cwd_choose_def] >> rw[] >> metis_tac[]
QED

Theorem cwd_choose_sound:
  !is i js. cwd_choose eligible src r is = SOME (i,js) ==>
     i < LENGTH src /\ eligible i r /\ cwm_valid (SND (EL i src)) (SND r) js
Proof
  Induct >> simp[cwd_choose_def] >> rw[] >> gvs[cwd_usable_def,EVERY_MEM,cwm_first_exact]
QED

Theorem cwd_suggest_valid:
  !dst. cwd_valid eligible src (cwd_suggest eligible src dst) dst
Proof
  Induct >> simp[cwd_suggest_def,cwd_valid_def] >>
  gen_tac >> Cases_on `cwd_choose eligible src h (COUNT_LIST (LENGTH src))` >>
  fs[cwd_suggest_def,cwd_valid_def] >>
  PairCases_on `x` >> fs[cwd_valid_def] >> metis_tac[cwd_choose_sound]
QED

Theorem cwd_residual_exact:
  !dst. cwd_debt (cwd_suggest eligible src dst) dst =
    FILTER (λr. ~?i. i < LENGTH src /\ eligible i r /\
                   set (SND (EL i src)) SUBSET set (SND r)) dst
Proof
  Induct >> simp[cwd_suggest_def,cwd_debt_def] >>
  gen_tac >> Cases_on `cwd_choose eligible src h (COUNT_LIST (LENGTH src))` >>
  fs[cwd_debt_def,cwd_suggest_def]
  >- (fs[cwd_choose_none,MEM_COUNT_LIST,cwd_usable_def,EVERY_MEM,SUBSET_DEF] >> metis_tac[]) >>
  PairCases_on `x` >>
  `x0 < LENGTH src /\ eligible x0 h /\ cwm_valid (SND (EL x0 src)) (SND h) x1`
    by metis_tac[cwd_choose_sound] >>
  `?i. i < LENGTH src /\ eligible i h /\ set (SND (EL i src)) SUBSET set (SND h)`
     by (qexists_tac `x0` >> simp[SUBSET_DEF] >> metis_tac[cwm_member]) >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem cwd_total_positions:
  !f. cwd_merge ks (MAP SOME f) [] = SOME (cwt_picks f ks)
Proof
  Induct >> simp[cwd_merge_def,cwt_picks_def] >>
  gen_tac >> PairCases_on `h` >> fs[cwd_merge_def,cwt_picks_def]
QED

Theorem cwd_current_inferred:
  valid_picks w ks src ==>
  ((common_decision live certified dst w = 0) <=>
   live = certified /\ dst <> [] /\
   IS_SOME (cwd_find w (FILTER (λr. ~?i. i < LENGTH src /\ eligible i r /\
                                 set (SND (EL i src)) SUBSET set (SND r)) dst)))
Proof
  strip_tac >> Cases_on `live = certified` >> gvs[wrong_scope_refused] >>
  mp_tac (Q.SPECL [] (Q.INST [`eligible` |-> `eligible`, `ds` |-> `cwd_suggest eligible src dst`,
    `scope` |-> `certified`, `ks` |-> `ks`, `w` |-> `w`] cwd_current)) >>
  simp[cwd_suggest_valid,cwd_residual_exact]
QED
