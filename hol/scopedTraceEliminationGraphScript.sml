Theory scopedTraceEliminationGraph
Ancestors scopedTraceElimination commonWitnessTableMap commonWitnessOptionMap receiptCells
          list rich_list pair option arithmetic

(* NONE records an exact projection of the event and its ordered options.
   SOME slots records an explicit map, allowing a new event and options.
   Every occurrence has an image, even when the same value appears twice. *)
Definition stg_map_def:
  stg_map (src : num # num list) dst (m : num list option) <=>
    case m of NONE => src = dst | SOME slots =>
      SND src <> [] /\ cwt_check_options (SND src) (SND dst) slots
End
Triviality stg_map_cases:
  stg_map (src : num # num list) dst (m : num list option) <=>
    case m of NONE => src = dst | SOME slots =>
      SND src <> [] /\ LENGTH slots = LENGTH (SND src) /\
      !k. k < LENGTH (SND src) ==>
        EL k slots < LENGTH (SND dst) /\ EL (EL k slots) (SND dst) = EL k (SND src)
Proof Cases_on `m` >> simp[stg_map_def,cwt_check_options_exact,cwm_valid_def]
QED
Definition stg_pos_def:
  stg_pos (m : num list option) k = case m of NONE => SOME k | SOME slots => oEL k slots
End
Definition stg_compose_def:
  stg_compose (a : num list option) (b : num list option) =
    case a of NONE => SOME b | SOME src =>
    case b of NONE => SOME a | SOME mid =>
      if EVERY (λj. j < LENGTH mid) src then SOME (SOME (MAP (λj. EL j mid) src)) else NONE
End

Theorem stg_map_at:
  stg_map src dst m /\ oEL k (SND src) = SOME w ==>
    ?j. stg_pos m k = SOME j /\ oEL j (SND dst) = SOME w
Proof
  Cases_on `m` >> simp[stg_map_cases,stg_pos_def,oEL_EQ_EL] >> metis_tac[]
QED

Theorem stg_pos_compose:
  stg_compose a b = SOME c ==>
    !k. stg_pos c k = OPTION_BIND (stg_pos a k) (stg_pos b)
Proof
  Cases_on `a` >> Cases_on `b` >> simp[stg_compose_def,stg_pos_def] >>
  rw[] >> gvs[stg_pos_def,EVERY_EL,oEL_THM] >>
  Cases_on `k < LENGTH x` >> gvs[EL_MAP,stg_pos_def,oEL_THM]
QED

Theorem stg_map_compose:
  stg_map src mid a /\ stg_map mid dst b ==>
    ?c. stg_compose a b = SOME c /\ stg_map src dst c
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[stg_compose_def,stg_map_cases,EVERY_EL] >> rpt strip_tac >> gvs[] >>
  simp[stg_map_cases,EL_MAP] >> metis_tac[]
QED

(* A selected source occurrence has a unique intermediate and final slot.
   The witness is an input to the theorem and need not be the one used to
   construct or validate either map. *)
Theorem stg_occurrence_composes:
  stg_map src mid a /\ stg_map mid dst b /\ oEL k (SND src) = SOME w ==>
    ?c j l. stg_compose a b = SOME c /\ stg_map src dst c /\
      stg_pos a k = SOME j /\ oEL j (SND mid) = SOME w /\
      stg_pos b j = SOME l /\ stg_pos c k = SOME l /\ oEL l (SND dst) = SOME w
Proof
  rpt strip_tac >> drule_all stg_map_compose >> strip_tac >>
  `?j. stg_pos a k = SOME j /\ oEL j (SND mid) = SOME w` by metis_tac[stg_map_at] >>
  `?l. stg_pos b j = SOME l /\ oEL l (SND dst) = SOME w` by metis_tac[stg_map_at] >>
  drule stg_pos_compose >> disch_then (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]
QED


Triviality stg_oel_ext:
  !xs ys : num list. (!k. oEL k xs = oEL k ys) ==> xs = ys
Proof
  rpt strip_tac >>
  `!k. k < LENGTH xs <=> k < LENGTH ys` by
    (gen_tac >> first_x_assum (qspec_then `k` mp_tac) >>
     Cases_on `k < LENGTH xs` >> Cases_on `k < LENGTH ys` >> simp[oEL_THM]) >>
  `LENGTH xs = LENGTH ys` by
    (qpat_x_assum `!k. k < _ <=> _` (fn t => mp_tac (Q.SPEC `LENGTH (xs : num list)` t) >>
        mp_tac (Q.SPEC `LENGTH (ys : num list)` t)) >> decide_tac) >>
  irule LIST_EQ >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!k. oEL k _ = oEL k _` (qspec_then `x` mp_tac) >> gvs[oEL_THM]
QED

Theorem stg_pos_ext:
  (!k. stg_pos a k = stg_pos b k) ==> a = b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[stg_pos_def]
  >- (qexists_tac `LENGTH (x : num list)` >> simp[oEL_THM])
  >- (qexists_tac `LENGTH (x : num list)` >> simp[oEL_THM]) >>
  metis_tac[stg_oel_ext]
QED

Triviality stg_function_compose:
  stg_compose a b = SOME c ==>
    stg_pos c = (λk. OPTION_BIND (stg_pos a k) (stg_pos b))
Proof simp[FUN_EQ_THM] >> metis_tac[stg_pos_compose]
QED

Theorem stg_associative:
  stg_compose a b = SOME ab /\ stg_compose b c = SOME bc /\
  stg_compose ab c = SOME l /\ stg_compose a bc = SOME r ==> l = r
Proof
  strip_tac >> irule stg_pos_ext >> gen_tac >>
  `stg_pos l k = OPTION_BIND (stg_pos ab k) (stg_pos c) /\
   stg_pos r k = OPTION_BIND (stg_pos a k) (stg_pos bc) /\
   stg_pos ab k = OPTION_BIND (stg_pos a k) (stg_pos b)` by metis_tac[stg_pos_compose] >>
  `stg_pos bc = (λj. OPTION_BIND (stg_pos b j) (stg_pos c))` by metis_tac[stg_function_compose] >>
  Cases_on `stg_pos a k` >> fs[]
QED

Theorem stg_map_associative:
  stg_map s t a /\ stg_map t u b /\ stg_map u v c ==>
    ?ab bc out. stg_compose a b = SOME ab /\ stg_compose b c = SOME bc /\
      stg_compose ab c = SOME out /\ stg_compose a bc = SOME out /\ stg_map s v out
Proof
  strip_tac >>
  `?ab. stg_compose a b = SOME ab /\ stg_map s u ab` by metis_tac[stg_map_compose] >>
  `?bc. stg_compose b c = SOME bc /\ stg_map t v bc` by metis_tac[stg_map_compose] >>
  `?l. stg_compose ab c = SOME l /\ stg_map s v l` by metis_tac[stg_map_compose] >>
  `?r. stg_compose a bc = SOME r /\ stg_map s v r` by metis_tac[stg_map_compose] >>
  metis_tac[stg_associative]
QED

(* A branch retains the actual node and row occurrence in each full table.
   The path through the branch has one row per cut, even when other rows of
   the same destination table draw on different providers. *)
Datatype:
  stg_cell = STGCell num (num list) num (num # num list)
End
Datatype:
  stg_branch = STGSeed stg_cell num | STGVia stg_branch stg_cell (num list option)
End
Datatype:
  stg_reason = STGLeaf (num list) | STGFrom ((num # num # num list option) list)
End
Definition stg_row_def:
  stg_row (STGCell i s j row) = row
End
Definition stg_scope_def:
  stg_scope (STGCell i s j row) = s
End
Definition stg_occ_def:
  stg_occ (STGCell i s j row) = j
End
Definition stg_index_def:
  stg_index (STGCell i s j row) = i
End
Definition stg_first_def:
  stg_first (STGSeed c k) = c /\ stg_first (STGVia b d m) = stg_first b
End
Definition stg_tip_def:
  stg_tip (STGSeed c k) = c /\ stg_tip (STGVia b d m) = d
End
Definition stg_pick_def:
  stg_pick (STGSeed c k) = k /\ stg_pick (STGVia b d m) = stg_pick b
End
Definition stg_cells_def:
  stg_cells (STGSeed c k) = [c] /\ stg_cells (STGVia b d m) = stg_cells b ++ [d]
End
Definition stg_checked_def:
  stg_checked w (STGSeed c k) = (oEL k (SND (stg_row c)) = SOME w) /\
  stg_checked w (STGVia b d m) = (stg_checked w b /\ stg_map (stg_row (stg_tip b)) (stg_row d) m)
End
Definition stg_slots_def:
  stg_slots (src : num # num list) (m : num list option) =
    case m of NONE => cwm_id (SND src) | SOME ks => ks
End
Theorem stg_slots_valid:
  stg_map src dst m ==> cwm_valid (SND src) (SND dst) (stg_slots src m)
Proof Cases_on `m` >> simp[stg_slots_def,stg_map_cases,cwm_valid_def] >> metis_tac[cwm_identity,cwm_valid_def]
QED
Definition stg_current_def:
  stg_current (STGSeed c k) = k /\
  stg_current (STGVia b d m) = EL (stg_current b) (stg_slots (stg_row (stg_tip b)) m)
End
Theorem stg_current_valid:
  !b. stg_checked w b ==> oEL (stg_current b) (SND (stg_row (stg_tip b))) = SOME w
Proof
  Induct >> simp[stg_checked_def,stg_current_def,stg_tip_def] >>
  rpt strip_tac >> res_tac >> fs[oEL_EQ_EL] >>
  drule stg_slots_valid >> simp[cwm_valid_def]
QED

Definition stg_initial_def:
  stg_initial b = STEAt (stg_scope (stg_first b)) [stg_row (stg_first b)] [stg_pick b]
End
Triviality stg_initial_via:
  stg_initial (STGVia b d m) = stg_initial b
Proof simp[stg_initial_def,stg_first_def,stg_pick_def]
QED
Definition stg_hop_def:
  stg_hop src dst m = STEHop (stg_scope dst) [stg_row dst] [(0n,stg_slots (stg_row src) m)]
End
Definition stg_hops_def:
  stg_hops (STGSeed c k) = [] /\
  stg_hops (STGVia b d m) = stg_hops b ++ [stg_hop (stg_tip b) d m]
End
Theorem stg_end:
  !b. ste_end (stg_initial b) (stg_hops b) =
    STEAt (stg_scope (stg_tip b)) [stg_row (stg_tip b)] [stg_current b]
Proof
  Induct >> simp[stg_initial_via,stg_hops_def,stg_first_def,stg_tip_def,stg_current_def,
                 stg_pick_def,ste_end_def,ste_end_append,stg_hop_def,ste_step_def,cwt_picks_def] >>
  simp[stg_initial_def,stg_pick_def,stg_first_def]
QED

Triviality stg_single_map:
  stg_map src dst m ==> cwt_valid [src] [dst] [(0,stg_slots src m)]
Proof simp[cwt_valid_exact] >> metis_tac[stg_slots_valid]
QED

Theorem stg_stage_checks:
  !b. stg_checked w b ==> ste_check w (stg_initial b) (stg_hops b)
Proof
  Induct
  >- simp[stg_checked_def,stg_initial_def,stg_hops_def,stg_first_def,stg_pick_def,
          ste_check_def,ste_picks_def,ste_rows_def,valid_picks_def,oEL_EQ_EL] >>
  simp[stg_checked_def,stg_hops_def,ste_check_append] >>
  simp[stg_initial_via] >>
  rpt strip_tac >> simp[stg_end,stg_hop_def,ste_check_def,ste_rows_def,ste_picks_def,
                      ste_step_def,valid_picks_def,cwt_picks_def] >>
  metis_tac[stg_current_valid,oEL_EQ_EL,stg_single_map,stg_slots_valid,cwm_step]
QED

Definition stg_marks_def:
  stg_marks (STGSeed c k) = [STEMark (stg_scope c) (stg_occ c) (FST (stg_row c)) k] /\
  stg_marks (STGVia b d m) = stg_marks b ++
    [STEMark (stg_scope d) (stg_occ d) (FST (stg_row d)) (stg_current (STGVia b d m))]
End
Definition stg_unary_def:
  stg_unary (STEMark s j id k) = STEMark s 0 id k
End
Theorem stg_marks_project:
  !b. ste_marks (stg_initial b) (stg_hops b) 0 = MAP stg_unary (stg_marks b)
Proof
  Induct
  >- simp[stg_initial_def,stg_first_def,stg_pick_def,stg_hops_def,ste_marks_def,
          ste_at_def,ste_before_def,ste_end_def,stg_marks_def,stg_unary_def] >>
  simp[stg_initial_via] >>
  simp[stg_hops_def,ste_marks_append,ste_source_def,stg_hop_def,stg_marks_def,stg_unary_def] >>
  fs[ste_marks_def,stg_end,ste_before_def,ste_source_def,ste_at_def,ste_end_def,ste_step_def,
     cwt_picks_def,stg_current_def,GSYM APPEND_ASSOC]
QED

Theorem stg_replays:
  stg_checked w b ==>
  ste_path w (stg_scope (stg_first b)) [stg_row (stg_first b)] [stg_pick b] (stg_hops b) 0 =
    SOME (MAP stg_unary (stg_marks b))
Proof
  strip_tac >> simp[ste_path_def,GSYM stg_initial_def,stg_stage_checks,stg_end,ste_rows_def,
                     stg_marks_project]
QED

Datatype:
  stg_view = STGValue stg_cell num | STGParent stg_cell num num (num list option)
End

(* The authority predicate names the whole node, including the picks or
   incoming edges. A receiver supplies it from its checked source events.
   This reads a single ancestry branch after the host's graph-wide checks. *)
Definition stg_read_def:
  stg_read w approved graph i j =
    case oEL i graph of NONE => NONE | SOME (s,rows,reason) =>
      if ~approved i (s,rows,reason) \/ ~(j < LENGTH rows) then NONE else
      let c = STGCell i s j (EL j rows) in
      case reason of
        STGLeaf ks => if valid_picks w ks rows then SOME (STGValue c (EL j ks)) else NONE
      | STGFrom edges => if LENGTH edges <> LENGTH rows then NONE else
          let edge = EL j edges in if FST edge < i then
            SOME (STGParent c (FST edge) (FST (SND edge)) (SND (SND edge))) else NONE
End

Definition stg_extract_def:
  stg_extract w approved graph 0 i j = NONE /\
  stg_extract w approved graph (SUC fuel) i j =
    case stg_read w approved graph i j of
      NONE => NONE
    | SOME (STGValue c k) => SOME (STGSeed c k)
    | SOME (STGParent d p r m) =>
      case stg_extract w approved graph fuel p r of NONE => NONE | SOME b =>
        if stg_map (stg_row (stg_tip b)) (stg_row d) m then SOME (STGVia b d m) else NONE
End

(* Read a proposed derivation from its provider forwards. Its root, incoming
   edges and all node identities must coincide with the receiver's graph. *)
Definition stg_attested_def:
  (stg_attested w approved graph i j (STGSeed c k) <=>
    stg_read w approved graph i j = SOME (STGValue c k))
  /\
  (stg_attested w approved graph i j (STGVia b d m) <=>
    ?p r. stg_read w approved graph i j = SOME (STGParent d p r m) /\
      stg_attested w approved graph p r b /\ stg_map (stg_row (stg_tip b)) (stg_row d) m)
End
Definition stg_depth_def:
  stg_depth (STGSeed c k) = 1 /\ stg_depth (STGVia b d m) = SUC (stg_depth b)
End

Theorem stg_extract_exact:
  !fuel i j b. stg_extract w approved graph fuel i j = SOME b <=>
    stg_attested w approved graph i j b /\ stg_depth b <= fuel
Proof
  Induct >- (rpt gen_tac >> Cases_on `b` >> simp[stg_extract_def,stg_depth_def]) >>
  rpt gen_tac >> Cases_on `b` >>
  simp[stg_extract_def,stg_attested_def,stg_depth_def,AllCaseEqs()] >> metis_tac[]
QED

Triviality stg_value_read:
  stg_read w approved graph i j = SOME (STGValue c k) ==>
    oEL k (SND (stg_row c)) = SOME w
Proof
  simp[stg_read_def,AllCaseEqs(),EXISTS_PROD,stg_row_def,cwt_picks_exact,oEL_EQ_EL] >>
  rpt strip_tac >> gvs[stg_row_def] >> metis_tac[]
QED
Triviality stg_prior_read:
  stg_read w approved graph i j = SOME (STGParent d p r m) ==> p < i
Proof simp[stg_read_def,AllCaseEqs(),EXISTS_PROD] >> metis_tac[]
QED

Theorem stg_attested_sound:
  !b i j. stg_attested w approved graph i j b ==>
    stg_checked w b /\ stg_depth b <= SUC i
Proof
  Induct >> simp[stg_attested_def,stg_depth_def,stg_checked_def] >> rpt strip_tac
  >> imp_res_tac stg_prior_read >> imp_res_tac stg_value_read >> res_tac >> fs[]
QED

(* SUC i is a sufficient budget for every well-founded predecessor chain,
   regardless of the rest of the DAG or how many nodes other branches use. *)
Theorem stg_graph_replay:
  stg_extract w approved graph (SUC i) i j = SOME b <=>
  stg_attested w approved graph i j b /\
  ste_path w (stg_scope (stg_first b)) [stg_row (stg_first b)] [stg_pick b] (stg_hops b) 0 =
    SOME (MAP stg_unary (stg_marks b))
Proof metis_tac[stg_extract_exact,stg_attested_sound,stg_replays]
QED

(* Turn the chain into the one positions vector used by _original_leaf.
   The empty option inside SOME preserves an exact-row edge. *)
Definition stg_contract_def:
  stg_contract (STGSeed c k) = SOME NONE /\
  stg_contract (STGVia b d m) = OPTION_BIND (stg_contract b) (λa. stg_compose a m)
End

Theorem stg_pos_slots:
  stg_map src dst m /\ k < LENGTH (SND src) ==>
    stg_pos m k = SOME (EL k (stg_slots src m))
Proof Cases_on `m` >> simp[stg_map_cases,stg_pos_def,stg_slots_def,cwm_id_def,oEL_EQ_EL] >>
  rpt strip_tac >> gvs[EL_COUNT_LIST]
QED
Triviality stg_pass_contract:
  stg_map src mid a /\ stg_map mid dst b /\ stg_pos a k = SOME j /\ j < LENGTH (SND mid) ==>
    ?c. stg_compose a b = SOME c /\ stg_map src dst c /\
      stg_pos c k = SOME (EL j (stg_slots mid b))
Proof
  strip_tac >> drule_all stg_map_compose >> strip_tac >>
  qexists_tac `c` >> asm_rewrite_tac[] >>
  drule stg_pos_compose >> disch_then (qspec_then `k` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[stg_pos_slots]
QED
Theorem stg_contract_exact:
  !b. stg_checked w b ==>
    ?m. stg_contract b = SOME m /\ stg_map (stg_row (stg_first b)) (stg_row (stg_tip b)) m /\
      stg_pos m (stg_pick b) = SOME (stg_current b)
Proof
  Induct
  >- simp[stg_checked_def,stg_contract_def,stg_first_def,stg_tip_def,stg_pick_def,
          stg_current_def,stg_map_cases,stg_pos_def] >>
  simp[stg_checked_def,stg_contract_def,stg_first_def,stg_tip_def,stg_pick_def,stg_current_def] >>
  rpt strip_tac >> res_tac >> simp[] >>
  imp_res_tac stg_current_valid >> fs[oEL_EQ_EL] >> metis_tac[stg_pass_contract]
QED

Definition stg_cell_of_def:
  stg_cell_of (STGValue c k) = c /\ stg_cell_of (STGParent c p r m) = c
End
Definition stg_cited_def:
  stg_cited graph approved (STGCell i s j row) <=>
    ?rows reason. oEL i graph = SOME (s,rows,reason) /\ approved i (s,rows,reason) /\
      oEL j rows = SOME row
End
Triviality stg_read_cites:
  stg_read w approved graph i j = SOME v ==>
    stg_cited graph approved (stg_cell_of v) /\
    stg_index (stg_cell_of v) = i /\ stg_occ (stg_cell_of v) = j
Proof
  simp[stg_read_def,AllCaseEqs(),EXISTS_PROD] >>
  rpt strip_tac >> gvs[stg_cell_of_def,stg_cited_def,stg_index_def,stg_occ_def,oEL_EQ_EL] >>
  metis_tac[]
QED

Theorem stg_all_nodes_cited:
  !b i j. stg_attested w approved graph i j b ==>
    EVERY (stg_cited graph approved) (stg_cells b) /\
    stg_index (stg_tip b) = i /\ stg_occ (stg_tip b) = j
Proof
  Induct >> simp[stg_attested_def,stg_cells_def,stg_tip_def] >>
  metis_tac[stg_read_cites,stg_cell_of_def]
QED

(* Two destination rows select different providers. Two equal 7s in the
   first provider carry distinguishable positions at the intermediate cut. *)
Definition stg_fork_def:
  stg_fork =
    [([10],[(4,[7;7])],STGLeaf [1]);
     ([11],[(99,[8;7])],STGLeaf [1]);
     ([20],[(10,[7;7;7]);(99,[8;7])],STGFrom [(0,0,SOME [0;2]);(1,0,NONE)]);
     ([31],[(99,[8;7]);(8,[7;7])],STGFrom [(2,1,NONE);(2,0,SOME [1;0;1])])]
End
Theorem stg_mixed_parent_observations:
  OPTION_MAP stg_marks (stg_extract 7 (λi n. T) stg_fork 4 3 0) =
    SOME [STEMark [11] 0 99 1; STEMark [20] 1 99 1; STEMark [31] 0 99 1] /\
  OPTION_MAP stg_marks (stg_extract 7 (λi n. T) stg_fork 4 3 1) =
    SOME [STEMark [10] 0 4 1; STEMark [20] 0 10 2; STEMark [31] 1 8 1] /\
  OPTION_BIND (stg_extract 7 (λi n. T) stg_fork 4 3 1) stg_contract =
    SOME (SOME [1;1]) /\
  stg_extract 7 (λi n. i <> 2) stg_fork 4 3 1 = NONE
Proof EVAL_TAC
QED

(* Re-attestation at another cut uses every actual node on this branch.
   Revoking an unrelated provider leaves its result intact. *)
Definition stg_consent_def:
  stg_consent approved graph i <=> ?n. oEL i graph = SOME n /\ approved i n
End
Triviality stg_read_gate:
  stg_read w approved graph i j =
    if stg_consent approved graph i then stg_read w (λa n. T) graph i j else NONE
Proof
  Cases_on `oEL i graph` >> simp[stg_read_def,stg_consent_def] >>
  PairCases_on `x` >> Cases_on `approved i (x0,x1,x2)` >> simp[stg_read_def,stg_consent_def]
QED
Triviality stg_read_authority:
  stg_read w approved graph i j = SOME v <=>
    stg_read w (λa n. T) graph i j = SOME v /\ stg_consent approved graph (stg_index (stg_cell_of v))
Proof
  Cases_on `stg_consent approved graph i` >>
  qspecl_then [`w`,`approved`,`graph`,`i`,`j`] mp_tac (Q.GENL [`w`,`approved`,`graph`,`i`,`j`] stg_read_gate) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[stg_read_cites]
QED
Theorem stg_regraft_exact:
  !b i j. stg_attested w approved graph i j b <=>
    stg_attested w (λa n. T) graph i j b /\
    EVERY (λc. stg_consent approved graph (stg_index c)) (stg_cells b)
Proof
  Induct >> simp[stg_attested_def,stg_cells_def] >>
  metis_tac[stg_read_authority,stg_cell_of_def]
QED
