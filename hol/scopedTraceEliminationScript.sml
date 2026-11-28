Theory scopedTraceElimination
Ancestors commonWitnessTableMap commonWitnessOptionMap receiptCells list rich_list option pair arithmetic

(* Case IDs label a row, but the graph projects a row by occurrence. The
   chosen alternative is likewise a position, even when two offers agree. *)
Datatype:
  ste_mark = STEMark (num list) num num num
End
Datatype:
  ste_state = STEAt (num list) ((num # num list) list) (num list)
End
Datatype:
  ste_hop = STEHop (num list) ((num # num list) list) ((num # num list) list)
End

Definition ste_rows_def:
  ste_rows (STEAt scope rows picks) = rows
End
Definition ste_picks_def:
  ste_picks (STEAt scope rows picks) = picks
End
Definition ste_scope_def:
  ste_scope (STEAt scope rows picks) = scope
End
Definition ste_step_def:
  ste_step (STEAt src rows ks) (STEHop dst target f) = STEAt dst target (cwt_picks f ks)
End
Definition ste_end_def:
  ste_end st [] = st /\ ste_end st (h::hs) = ste_end (ste_step st h) hs
End
Definition ste_check_def:
  ste_check w st [] = valid_picks w (ste_picks st) (ste_rows st) /\
  ste_check w st (STEHop dst target f::hs) =
    (valid_picks w (ste_picks st) (ste_rows st) /\ cwt_valid (ste_rows st) target f /\
     ste_check w (ste_step st (STEHop dst target f)) hs)
End

(* Follow the destination's cited row backwards to choose an ancestor.
   Its alternative comes forwards from that ancestor's checked proof. *)
Definition ste_source_def:
  ste_source [] j = j /\
  ste_source (STEHop dst target f::hs) j = FST (EL (ste_source hs j) f)
End
Definition ste_at_def:
  ste_at (STEAt scope rows picks) j = STEMark scope j (FST (EL j rows)) (EL j picks)
End
Definition ste_before_def:
  ste_before st [] j = [] /\
  ste_before st (h::hs) j =
    ste_at st (ste_source (h::hs) j)::ste_before (ste_step st h) hs j
End
Definition ste_marks_def:
  ste_marks st hs j = ste_before st hs j ++ [ste_at (ste_end st hs) j]
End
Definition ste_path_def:
  ste_path w scope rows picks hs j =
    let st = STEAt scope rows picks in
    if ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) then SOME (ste_marks st hs j)
    else NONE
End

Theorem ste_end_append:
  !xs st. ste_end st (xs ++ ys) = ste_end (ste_end st xs) ys
Proof Induct >> simp[ste_end_def]
QED
Theorem ste_check_end:
  !hs st. ste_check w st hs ==> valid_picks w (ste_picks (ste_end st hs)) (ste_rows (ste_end st hs))
Proof Induct >> simp[ste_check_def,ste_end_def] >> Cases_on `h` >> simp[ste_check_def,ste_end_def]
QED
Theorem ste_check_start:
  !hs st. ste_check w st hs ==> valid_picks w (ste_picks st) (ste_rows st)
Proof Cases >> simp[ste_check_def] >> Cases_on `h` >> simp[ste_check_def]
QED
Theorem ste_check_append:
  !xs st. ste_check w st (xs ++ ys) <=> ste_check w st xs /\ ste_check w (ste_end st xs) ys
Proof
  Induct >- (simp[ste_end_def,ste_check_def] >> metis_tac[ste_check_start]) >>
  Cases_on `h` >> simp[ste_check_def,ste_end_def] >> metis_tac[]
QED
Theorem ste_source_append:
  !xs j. ste_source (xs ++ ys) j = ste_source xs (ste_source ys j)
Proof Induct >> simp[ste_source_def] >> Cases_on `h` >> simp[ste_source_def]
QED
Theorem ste_before_append:
  !xs st j. ste_before st (xs ++ ys) j =
    ste_before st xs (ste_source ys j) ++ ste_before (ste_end st xs) ys j
Proof Induct >> simp[ste_before_def,ste_end_def,ste_source_append,GSYM APPEND_ASSOC] >>
      Cases_on `h` >> simp[ste_source_def,ste_source_append]
QED
Theorem ste_marks_append:
  ste_marks st (xs ++ ys) j =
    ste_before st xs (ste_source ys j) ++ ste_marks (ste_end st xs) ys j
Proof simp[ste_marks_def,ste_before_append,ste_end_append]
QED
Theorem ste_source_bound:
  !hs st j. ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
    ste_source hs j < LENGTH (ste_rows st)
Proof
  Induct >> simp[ste_end_def,ste_source_def] >> Cases_on `h` >> Cases_on `st` >>
  simp[ste_check_def,ste_step_def,ste_rows_def,ste_picks_def,ste_end_def,ste_source_def] >>
  metis_tac[cwt_valid_exact,ste_rows_def]
QED
Theorem ste_before_length:
  !hs st j. LENGTH (ste_before st hs j) = LENGTH hs
Proof Induct >> simp[ste_before_def]
QED
Theorem ste_mark_at_cut:
  !prefix st suffix j. EL (LENGTH prefix) (ste_marks st (prefix ++ suffix) j) =
      ste_at (ste_end st prefix) (ste_source suffix j)
Proof
  rpt gen_tac >> simp[ste_marks_append,EL_APPEND_EQN,ste_before_length] >>
  Cases_on `suffix` >> simp[ste_marks_def,ste_before_def,ste_end_def,ste_source_def]
QED

(* Collapse a checked chain into the very same whole-table position map.
   This normal form preserves both boundary picks on every final row. *)
Definition ste_composite_def:
  ste_composite rows [] = cwt_id rows /\
  ste_composite rows (STEHop dst target f::hs) = cwt_comp f (ste_composite target hs)
End
Definition ste_flat_def:
  ste_flat st [] = [] /\
  ste_flat st (h::hs) =
    let endst = ste_end st (h::hs) in
    [STEHop (ste_scope endst) (ste_rows endst) (ste_composite (ste_rows st) (h::hs))]
End

Theorem ste_comp_valid:
  !hs st. ste_check w st hs ==>
    cwt_valid (ste_rows st) (ste_rows (ste_end st hs)) (ste_composite (ste_rows st) hs)
Proof
  Induct >> simp[ste_end_def,ste_composite_def,cwt_identity] >>
  Cases_on `h` >> Cases_on `st` >>
  simp[ste_check_def,ste_step_def,ste_rows_def,ste_end_def,ste_composite_def] >>
  metis_tac[cwt_composes,ste_rows_def]
QED
Theorem ste_comp_picks:
  !hs st. ste_check w st hs ==>
    cwt_picks (ste_composite (ste_rows st) hs) (ste_picks st) = ste_picks (ste_end st hs)
Proof
  Induct >- (simp[ste_end_def,ste_check_def,ste_composite_def] >> metis_tac[cwt_picks_id]) >>
  Cases_on `h` >> Cases_on `st` >>
  simp[ste_check_def,ste_step_def,ste_rows_def,ste_picks_def,ste_end_def,ste_composite_def] >>
  metis_tac[cwt_picks_comp,ste_comp_valid,ste_rows_def,ste_picks_def]
QED
Theorem ste_flat_end:
  !hs st. ste_check w st hs ==> ste_check w st (ste_flat st hs) /\
    ste_end st (ste_flat st hs) = ste_end st hs
Proof
  Cases >- simp[ste_flat_def] >> gen_tac >> strip_tac >>
  imp_res_tac ste_comp_valid >> imp_res_tac ste_comp_picks >>
  imp_res_tac ste_check_end >> imp_res_tac ste_check_start >>
  Cases_on `ste_end st (h::t)` >> Cases_on `st` >>
  gvs[ste_flat_def,ste_scope_def,ste_rows_def,ste_picks_def,ste_check_def,ste_end_def,ste_step_def]
QED

Theorem ste_comp_source:
  !hs st j. ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
    FST (EL j (ste_composite (ste_rows st) hs)) = ste_source hs j
Proof
  Induct >- simp[ste_composite_def,ste_end_def,cwt_id_def,ste_source_def] >>
  Cases_on `h` >> rename1 `STEHop dst target f` >> Cases_on `st` >>
  rename1 `STEAt s rows ks` >>
  simp[ste_check_def,ste_rows_def,ste_step_def,ste_end_def,ste_source_def,ste_composite_def] >>
  rpt strip_tac >>
  `cwt_valid target (ste_rows (ste_end (STEAt dst target (cwt_picks f ks)) hs))
        (ste_composite target hs)` by metis_tac[ste_comp_valid,ste_rows_def] >>
  `j < LENGTH (ste_composite target hs)` by fs[cwt_valid_exact] >>
  simp[cwt_comp_def,EL_MAP] >> metis_tac[ste_rows_def]
QED

Definition ste_boundary_def:
  ste_boundary st hs j =
    if NULL hs then [ste_at st j]
    else [ste_at st (ste_source hs j); ste_at (ste_end st hs) j]
End
Theorem ste_flat_marks:
  !hs st j. ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
    ste_marks st (ste_flat st hs) j = ste_boundary st hs j
Proof
  Cases >- simp[ste_marks_def,ste_boundary_def,ste_flat_def,ste_end_def,ste_before_def] >>
  rpt strip_tac >>
  drule (Q.SPECL [`h::t`,`st`] ste_flat_end) >> strip_tac >>
  drule_all (Q.SPECL [`h::t`,`st`,`j`] ste_comp_source) >> strip_tac >>
  PURE_REWRITE_TAC [ste_marks_def] >>
  qpat_assum `ste_end st (ste_flat st _) = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp_tac (srw_ss()) [ste_boundary_def,ste_flat_def,LET_THM,ste_before_def,ste_source_def] >>
  metis_tac[]
QED

Triviality ste_normal_single:
  ste_check w st [h] ==> ste_flat st [h] = [h]
Proof
  Cases_on `st` >> Cases_on `h` >>
  simp[ste_check_def,ste_flat_def,ste_composite_def,ste_end_def,ste_step_def,
       ste_rows_def,ste_scope_def,LET_THM] >> metis_tac[cwt_id_right]
QED
Theorem ste_flat_idempotent:
  !hs st. ste_check w st hs ==> ste_flat st (ste_flat st hs) = ste_flat st hs
Proof
  Cases >- simp[ste_flat_def] >> rpt strip_tac >>
  `?z. ste_flat st (h::t) = [z]` by simp[ste_flat_def,LET_THM] >>
  metis_tac[ste_normal_single,ste_flat_end]
QED

Definition ste_elim_def:
  ste_elim observe w st hs j =
    if ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) then SOME (observe (ste_marks st hs j))
    else NONE
End
Theorem ste_elim_path:
  ste_elim observe w (STEAt s rows ks) hs j = OPTION_MAP observe (ste_path w s rows ks hs j)
Proof rw[ste_elim_def,ste_path_def,LET_THM]
QED

(* A particular resident may identify different trails. At this row it is
   safe to forget all intermediate cuts exactly when it identifies this
   recovered sequence with its two boundary marks. *)
Theorem ste_flat_at_observer:
  ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
  (ste_elim observe w st hs j = ste_elim observe w st (ste_flat st hs) j <=>
   observe (ste_marks st hs j) = observe (ste_boundary st hs j))
Proof simp[ste_elim_def] >> metis_tac[ste_flat_end,ste_flat_marks]
QED

(* Such a resident can run from a compacted archive throughout the checked
   domain precisely when its observation descends to the actual normal
   map. Out-of-range queries retain their ordinary NONE result. *)
Theorem ste_factors_through_flat:
  ((!hs. ste_check w st hs ==> ste_elim see w st hs j = ste_elim see w st (ste_flat st hs) j) <=>
   (?run. !hs. ste_check w st hs ==> ste_elim see w st hs j = run (ste_flat st hs)))
Proof
  eq_tac >- (strip_tac >> qexists_tac `λhs. ste_elim see w st hs j` >> simp[]) >>
  metis_tac[ste_flat_idempotent,ste_flat_end]
QED
Theorem ste_factors_by_fibres:
  ((?run. !hs. ste_check w st hs ==> ste_elim see w st hs j = run (ste_flat st hs)) <=>
   !xs ys. ste_check w st xs /\ ste_check w st ys /\ ste_flat st xs = ste_flat st ys ==>
       ste_elim see w st xs j = ste_elim see w st ys j)
Proof
  eq_tac >- metis_tac[] >> strip_tac >>
  irule (iffLR ste_factors_through_flat) >> metis_tac[ste_flat_idempotent,ste_flat_end]
QED

Theorem ste_forgotten_duplicate:
  i <= 1 ==>
  ste_path 7 [10] [(10,[7])] [0]
    [STEHop [20] [(20,[7;7])] [(0,[i])];STEHop [30] [(30,[7])] [(0,[0;0])]] 0 =
     SOME [STEMark [10] 0 10 0; STEMark [20] 0 20 i; STEMark [30] 0 30 0]
Proof strip_tac >> `i = 0 \/ i = 1` by decide_tac >> gvs[] >> EVAL_TAC
QED

Theorem ste_same_map_different_intermediate:
  let st = STEAt [10] [(10,[7])] [0];
      first = λi. [STEHop [20] [(20,[7;7])] [(0,[i])];STEHop [30] [(30,[7])] [(0,[0;0])]];
      peek = λms. oEL 1 ms in
  ste_flat st (first 0) = [STEHop [30] [(30,[7])] [(0,[0])]] /\
  ste_flat st (first 1) = ste_flat st (first 0) /\
  ste_elim peek 7 st (first 0) 0 = SOME (SOME (STEMark [20] 0 20 0)) /\
  ste_elim peek 7 st (first 1) 0 = SOME (SOME (STEMark [20] 0 20 1)) /\
  ste_elim peek 7 st (ste_flat st (first 0)) 0 = SOME (SOME (STEMark [30] 0 30 0))
Proof EVAL_TAC
QED

(* An issuer supplies its validation of each concrete table, scope and
   pick vector. Compacting can erase a denied intermediate even when the
   two surviving endpoint attestations are accepted. *)
Definition ste_cuts_def:
  ste_cuts st [] = [st] /\ ste_cuts st (h::hs) = st::ste_cuts (ste_step st h) hs
End
Definition ste_open_def:
  ste_open auth observe w st hs j =
    if EVERY auth (ste_cuts st hs) then ste_elim observe w st hs j else NONE
End
Theorem ste_attest_append:
  !xs st. EVERY auth (ste_cuts st (xs ++ ys)) <=>
          EVERY auth (ste_cuts st xs) /\ EVERY auth (ste_cuts (ste_end st xs) ys)
Proof
  `!hs s. EVERY auth (ste_cuts s hs) ==> auth s` by (Cases >> simp[ste_cuts_def]) >>
  Induct >> simp[ste_cuts_def,ste_end_def] >> metis_tac[]
QED
Theorem ste_cut_open:
  ste_open auth see w st (xs ++ ys) j = SOME z <=>
  EVERY auth (ste_cuts st xs) /\ EVERY auth (ste_cuts (ste_end st xs) ys) /\
  ste_check w st xs /\ ste_check w (ste_end st xs) ys /\
  j < LENGTH (ste_rows (ste_end (ste_end st xs) ys)) /\
  z = see (ste_before st xs (ste_source ys j) ++ ste_marks (ste_end st xs) ys j)
Proof rw[ste_open_def,ste_elim_def,ste_attest_append,ste_check_append,ste_end_append,ste_marks_append] >> metis_tac[]
QED

(* The mark belongs to the witnessed case at this very cut. This is a
   bound on the original table and its offered alternative, for every
   position of the reconstructed path, including both endpoints. *)
Theorem ste_case_at_each_cut:
  ste_check w st (xs ++ ys) /\ j < LENGTH (ste_rows (ste_end st (xs ++ ys))) ==>
  let mid = ste_end st xs; i = ste_source ys j; k = EL i (ste_picks mid);
      row = EL i (ste_rows mid) in
  i < LENGTH (ste_rows mid) /\ k < LENGTH (SND row) /\ EL k (SND row) = w /\
  EL (LENGTH xs) (ste_marks st (xs ++ ys) j) = STEMark (ste_scope mid) i (FST row) k
Proof
  strip_tac >> fs[ste_end_append,ste_check_append] >>
  `ste_source ys j < LENGTH (ste_rows (ste_end st xs))` by metis_tac[ste_source_bound] >>
  `valid_picks w (ste_picks (ste_end st xs)) (ste_rows (ste_end st xs))`
      by metis_tac[ste_check_start] >>
  simp[LET_THM,ste_mark_at_cut] >> Cases_on `ste_end st xs` >>
  gvs[ste_at_def,ste_rows_def,ste_scope_def,ste_picks_def,cwt_picks_exact]
QED
Theorem ste_cuts_endpoints:
  !hs st. EVERY auth (ste_cuts st hs) ==> auth st /\ auth (ste_end st hs)
Proof Induct >> simp[ste_cuts_def,ste_end_def] >> metis_tac[]
QED
Triviality ste_cuts_flat:
  !hs st. ste_check w st hs ==>
    (EVERY auth (ste_cuts st (ste_flat st hs)) <=> auth st /\ auth (ste_end st hs))
Proof
  Cases >- simp[ste_flat_def,ste_cuts_def,ste_end_def] >>
  rpt strip_tac >> drule (Q.SPECL [`h::t`,`st`] ste_flat_end) >> strip_tac >>
  `?z. ste_flat st (h::t) = [z]` by simp[ste_flat_def] >>
  gvs[ste_cuts_def,ste_end_def]
QED
Theorem ste_flat_permission_and_observation:
  ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
  (ste_open auth see w st hs j = ste_open auth see w st (ste_flat st hs) j <=>
   (auth st /\ auth (ste_end st hs) ==>
     EVERY auth (ste_cuts st hs) /\ see (ste_marks st hs j) = see (ste_boundary st hs j)))
Proof
  strip_tac >> drule_all ste_flat_marks >> strip_tac >>
  drule (Q.SPECL [`hs`,`st`] ste_cuts_flat) >> disch_then (qspec_then `auth` assume_tac) >>
  drule (Q.SPECL [`hs`,`st`] ste_flat_end) >> strip_tac >>
  `EVERY auth (ste_cuts st hs) ==> auth st /\ auth (ste_end st hs)`
     by metis_tac[ste_cuts_endpoints] >>
  Cases_on `EVERY auth (ste_cuts st hs)` >> Cases_on `auth st /\ auth (ste_end st hs)` >>
  asm_rewrite_tac[ste_open_def,ste_elim_def] >> metis_tac[SOME_11,NOT_SOME_NONE]
QED
