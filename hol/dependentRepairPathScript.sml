Theory dependentRepairPath
Ancestors
  dependentRepairAtlas dependentRepairComposition dependentRepairSupport
  list pair pred_set option arithmetic

(* A step carries its original directed edge and opaque row tag. Backwards
   traversal witnesses symmetric equality across that edge. *)
Definition drx_source_def:
  drx_source (back,((u,v),tag)) = if back then v else u
End

Definition drx_target_def:
  drx_target (back,((u,v),tag)) = if back then u else v
End

Definition drx_path_def:
  (drx_path rows x [] y <=> x = y) /\
  (drx_path rows x (st::rest) y <=>
     MEM (SND st) rows /\ drx_source st = x /\ drx_path rows (drx_target st) rest y)
End

Theorem drx_path_append:
  !left x. drx_path rows x (left ++ right) y <=>
    ?z. drx_path rows x left z /\ drx_path rows z right y
Proof
  Induct >> simp[drx_path_def] >> metis_tac[]
QED

Theorem drx_path_mono:
  !steps x. drx_path rows x steps y /\ (!e. MEM e rows ==> MEM e more) ==>
    drx_path more x steps y
Proof
  Induct >> simp[drx_path_def] >> metis_tac[]
QED

Triviality drx_single_row:
  MEM ((a,b),tag) rows /\ drp_law (MAP FST rows) f ==> f a = f b
Proof
  strip_tac >>
  `MEM (a,b) (MAP FST rows)` by (simp[MEM_MAP] >> metis_tac[FST]) >>
  metis_tac[drp_law_def]
QED

Triviality drx_step_law:
  MEM (SND st) rows /\ drp_law (MAP FST rows) f ==>
    f (drx_source st) = f (drx_target st) /\
    f (drx_source st) = f (FST (FST (SND st)))
Proof
  PairCases_on `st` >> Cases_on `st0` >>
  simp[drx_source_def,drx_target_def] >> metis_tac[drx_single_row]
QED

Theorem drx_path_law:
  !steps x. drx_path rows x steps y /\ drp_law (MAP FST rows) f ==> f x = f y
Proof
  Induct >> simp[drx_path_def] >> metis_tac[drx_step_law]
QED

Theorem drp_same_partition:
  (!e. MEM e es <=> MEM e fs) ==>
  (drp_rep es x = drp_rep es y <=> drp_rep fs x = drp_rep fs y)
Proof
  simp[drp_predicates_separate,drp_law_def]
QED

(* A single new identification merges exactly its two old classes. *)
Theorem drp_join_classes:
  (drp_rep ((a,b)::es) x = drp_rep ((a,b)::es) y) <=>
  drp_rep es x = drp_rep es y \/
  (drp_rep es x = drp_rep es a /\ drp_rep es b = drp_rep es y) \/
  (drp_rep es x = drp_rep es b /\ drp_rep es a = drp_rep es y)
Proof
  `(drp_rep ((a,b)::es) x = drp_rep ((a,b)::es) y) <=>
   (drp_rep (es ++ [(a,b)]) x = drp_rep (es ++ [(a,b)]) y)`
    by (irule drp_same_partition >> simp[DISJ_COMM]) >>
  pop_assum SUBST1_TAC >>
  simp[drp_rep_append,drp_map_def,drp_rep_def,drp_rename_def] >>
  rw[] >> metis_tac[]
QED

(* For a connected pair, omit the head edge whenever the tail already
   connects it. Otherwise the head bridges two distinct tail components.
   The two recursive routes stay inside these components. *)
Definition drx_route_def:
  drx_route [] x y = [] /\
  drx_route (((a,b),tag)::rows) x y =
    let rep = drp_rep (MAP FST rows) in
    if x = y then []
    else if rep x = rep y then drx_route rows x y
    else if rep x = rep a then
      drx_route rows x a ++ (F,((a,b),tag)) :: drx_route rows b y
    else
      drx_route rows x b ++ (T,((a,b),tag)) :: drx_route rows a y
End

Theorem drx_route_sound:
  !rows x y. drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y ==>
       drx_path rows x (drx_route rows x y) y
Proof
  Induct >- simp[drp_rep_def,drx_route_def,drx_path_def] >>
  gen_tac >> PairCases_on `h` >> rename1 `((a,b),tag)::rows` >>
  simp[drp_join_classes] >> rpt strip_tac >>
  rw[drx_route_def,drx_path_def,drx_path_append] >>
  fs[] >> metis_tac[drx_path_mono,drx_path_def,drx_source_def,drx_target_def,MEM]
QED

(* Every row visited by a path belongs to the source component, including
   those traversed backwards. *)
Theorem drx_path_row_component:
  !steps x. drx_path rows x steps y /\ drp_law (MAP FST rows) f /\
    MEM row (MAP SND steps) ==>
    MEM row rows /\ f (FST (FST row)) = f x
Proof
  Induct >> simp[drx_path_def] >> metis_tac[drx_step_law]
QED

Triviality drx_join_trails:
  drx_path rows x left (drx_source st) /\
  drx_path rows (drx_target st) right y /\
  drp_law (MAP FST rows) f /\ f (drx_source st) <> f (drx_target st) /\
  ALL_DISTINCT (MAP SND left) /\ ALL_DISTINCT (MAP SND right) ==>
  ALL_DISTINCT (MAP SND (left ++ st::right))
Proof
  strip_tac >>
  `~MEM (SND st) rows` by metis_tac[drx_step_law] >>
  `f x = f (drx_source st)` by metis_tac[drx_path_law] >>
  simp[ALL_DISTINCT_APPEND] >> metis_tac[drx_path_row_component]
QED

Triviality drx_join_routes:
  drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) (drx_source st) /\
  drp_rep (MAP FST rows) (drx_target st) = drp_rep (MAP FST rows) y /\
  drp_rep (MAP FST rows) x <> drp_rep (MAP FST rows) y /\
  ALL_DISTINCT (MAP SND (drx_route rows x (drx_source st))) /\
  ALL_DISTINCT (MAP SND (drx_route rows (drx_target st) y)) ==>
  ALL_DISTINCT (MAP SND (drx_route rows x (drx_source st) ++
                         st::drx_route rows (drx_target st) y))
Proof
  metis_tac[drx_route_sound,drp_rep_law,drx_join_trails]
QED

Theorem drx_route_distinct:
  !rows x y. drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y ==>
    ALL_DISTINCT (MAP SND (drx_route rows x y))
Proof
  Induct >- simp[drx_route_def] >>
  gen_tac >> PairCases_on `h` >> rename1 `((a,b),tag)::rows` >>
  rpt gen_tac >> simp[drp_join_classes] >> strip_tac >>
  rw[drx_route_def] >> fs[] >>
  metis_tac[SIMP_RULE (srw_ss()) [drx_source_def,drx_target_def]
      (Q.INST [`st` |-> `(F,((a,b),tag))`] drx_join_routes),
    SIMP_RULE (srw_ss()) [drx_source_def,drx_target_def]
      (Q.INST [`st` |-> `(T,((a,b),tag))`] drx_join_routes)]
QED

Theorem drx_route_length:
  drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y ==>
    LENGTH (drx_route rows x y) <= LENGTH rows
Proof
  strip_tac >> qabbrev_tac `out = MAP SND (drx_route rows x y)` >>
  `ALL_DISTINCT out` by metis_tac[drx_route_distinct] >>
  `set out SUBSET set rows` by
    (simp[Abbr`out`,SUBSET_DEF] >> metis_tac[drx_path_row_component,drx_route_sound,drp_rep_law]) >>
  `CARD (set out) <= CARD (set rows)` by simp[CARD_SUBSET] >>
  `CARD (set out) = LENGTH out` by simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (set rows) <= LENGTH rows` by simp[CARD_LIST_TO_SET] >>
  fs[Abbr`out`] >> DECIDE_TAC
QED

(* Vertices are counted with their first position. A self-loop or a cycle
   of differently tagged edges would repeat a vertex as well. *)
Definition drx_vertices_def:
  drx_vertices x steps = x :: MAP drx_target steps
End

Theorem drx_path_vertex_component:
  !steps x. drx_path rows x steps y /\ drp_law (MAP FST rows) f /\
    MEM z (drx_vertices x steps) ==> f z = f x
Proof
  Induct >> simp[drx_path_def,drx_vertices_def] >>
  fs[drx_vertices_def] >> metis_tac[drx_step_law]
QED

Triviality drx_join_vertices:
  drx_path rows x left (drx_source st) /\
  drx_path rows (drx_target st) right y /\
  drp_law (MAP FST rows) f /\ f (drx_source st) <> f (drx_target st) /\
  ALL_DISTINCT (drx_vertices x left) /\ ALL_DISTINCT (drx_vertices (drx_target st) right)
  ==> ALL_DISTINCT (drx_vertices x (left ++ st::right))
Proof
  strip_tac >>
  `f x = f (drx_source st)` by metis_tac[drx_path_law] >>
  `drx_vertices x (left ++ st::right) =
     drx_vertices x left ++ drx_vertices (drx_target st) right` by simp[drx_vertices_def] >>
  pop_assum SUBST1_TAC >> simp[ALL_DISTINCT_APPEND] >>
  metis_tac[drx_path_vertex_component]
QED

Triviality drx_join_vertex_routes:
  drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) (drx_source st) /\
  drp_rep (MAP FST rows) (drx_target st) = drp_rep (MAP FST rows) y /\
  drp_rep (MAP FST rows) x <> drp_rep (MAP FST rows) y /\
  ALL_DISTINCT (drx_vertices x (drx_route rows x (drx_source st))) /\
  ALL_DISTINCT (drx_vertices (drx_target st) (drx_route rows (drx_target st) y)) ==>
  ALL_DISTINCT (drx_vertices x (drx_route rows x (drx_source st) ++
                                st::drx_route rows (drx_target st) y))
Proof
  metis_tac[drx_route_sound,drp_rep_law,drx_join_vertices]
QED

Theorem drx_route_simple:
  !rows x y. drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y ==>
    ALL_DISTINCT (drx_vertices x (drx_route rows x y))
Proof
  Induct >- simp[drx_route_def,drx_vertices_def] >>
  gen_tac >> PairCases_on `h` >> rename1 `((a,b),tag)::rows` >>
  rpt gen_tac >> simp[drp_join_classes] >> strip_tac >>
  rw[drx_route_def] >> fs[] >> TRY (simp[drx_vertices_def] >> NO_TAC) >>
  metis_tac[SIMP_RULE (srw_ss()) [drx_source_def,drx_target_def]
      (Q.INST [`st` |-> `(F,((a,b),tag))`] drx_join_vertex_routes),
    SIMP_RULE (srw_ss()) [drx_source_def,drx_target_def]
      (Q.INST [`st` |-> `(T,((a,b),tag))`] drx_join_vertex_routes)]
QED

Definition drx_find_def:
  drx_find rows x y =
    if drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y then
      SOME (drx_route rows x y)
    else NONE
End

Theorem drx_find_sound:
  drx_find rows x y = SOME steps ==> drx_path rows x steps y
Proof rw[drx_find_def] >> metis_tac[drx_route_sound]
QED

Theorem drx_find_exact:
  IS_SOME (drx_find rows x y) <=> drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y
Proof rw[drx_find_def]
QED

Theorem drx_find_complete:
  drx_find rows x y = NONE <=> ~?steps. drx_path rows x steps y
Proof
  rw[drx_find_def] >> metis_tac[drx_route_sound,drx_path_law,drp_rep_law]
QED

(* Signed steps keep original tagged rows. Their factual cost is independent
   of traversal direction and includes every call on each traversed row. *)
Definition drx_grounds_def:
  drx_grounds steps = FLAT (MAP (λst. dra_ground (SND (SND st))) steps)
End

Definition drx_active_def:
  drx_active A atlas = FILTER (λrow. dra_support A (SND row)) atlas
End

Definition drx_explains_def:
  drx_explains atlas anchors steps <=>
    ?x y v w. MEM (x,v) anchors /\ MEM (y,w) anchors /\ v <> w /\
              drx_path atlas x steps y
End

Theorem drx_active_edges:
  MAP FST (drx_active A atlas) = dra_edges (dra_support A) atlas
Proof simp[drx_active_def,dra_edges_def]
QED

Theorem drx_path_filter:
  !steps x. drx_path (FILTER test rows) x steps y <=>
     drx_path rows x steps y /\ EVERY (λst. test (SND st)) steps
Proof Induct >> simp[drx_path_def,MEM_FILTER] >> metis_tac[]
QED

Theorem drx_path_grounds:
  drx_path (drx_active A atlas) x steps y <=>
  drx_path atlas x steps y /\ set (drx_grounds steps) SUBSET A
Proof
  simp[drx_active_def,drx_path_filter] >>
  `EVERY (λst. dra_support A (SND (SND st))) steps <=>
   set (drx_grounds steps) SUBSET A` suffices_by metis_tac[] >>
  Induct_on `steps` >> simp[drx_grounds_def,dra_support_def] >>
  fs[drx_grounds_def]
QED

Theorem drx_path_replay:
  drx_path (drx_active A atlas) x steps y ==>
  drx_path (drx_active (set (drx_grounds steps)) atlas) x steps y
Proof simp[drx_path_grounds]
QED

Theorem drx_path_native:
  dra_wf req atlas ==>
  (drx_path (FILTER (λrow. dra_replay fs (SND row)) atlas) x steps y <=>
   drx_path atlas x steps y /\ set (drx_grounds steps) SUBSET set fs)
Proof
  strip_tac >> rewrite_tac[GSYM drx_path_grounds] >>
  `FILTER (λrow. dra_replay fs (SND row)) atlas = drx_active (set fs) atlas`
    suffices_by simp[] >>
  fs[dra_wf_def,drx_active_def] >>
  Induct_on `atlas` >> simp[] >> rpt strip_tac >>
  `dra_replay fs (SND h) <=> dra_support (set fs) (SND h)`
    by metis_tac[dra_replay_exact,dra_support_def] >>
  CASE_TAC >> gvs[]
QED

Theorem drx_path_rep_sound:
  drx_path rows x steps y ==> drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y
Proof metis_tac[drx_path_law,drp_rep_law]
QED

Theorem drx_ground_collision:
  drx_explains atlas anchors steps /\ set (drx_grounds steps) SUBSET A ==>
  dra_collision atlas anchors A
Proof
  simp[drx_explains_def,dra_collision_def,drp_compatible] >>
  metis_tac[drx_path_grounds,drx_path_rep_sound,drx_active_edges]
QED

Theorem drx_collision_exact:
  dra_collision atlas anchors A <=>
  ?steps. drx_explains atlas anchors steps /\ set (drx_grounds steps) SUBSET A
Proof
  eq_tac >> strip_tac >-
   (fs[dra_collision_def,drp_compatible,drx_explains_def] >>
    metis_tac[drx_active_edges,drx_path_grounds,drx_route_sound]) >>
  metis_tac[drx_ground_collision]
QED

(* An available path may use surplus facts. On a minimal conflicting cut,
   every explaining path that it enables consumes the whole cut. *)
Theorem drx_min_collision_exact:
  drs_min U (dra_collision atlas anchors) d <=>
  d SUBSET U /\ (?steps. drx_explains atlas anchors steps /\ d = set (drx_grounds steps)) /\
  !steps. drx_explains atlas anchors steps ==> ~(set (drx_grounds steps) PSUBSET d)
Proof
  simp[drs_min_def,drx_collision_exact] >> eq_tac >> strip_tac
  >- (`set (drx_grounds steps) = d` by metis_tac[PSUBSET_DEF,SUBSET_REFL] >>
      metis_tac[SUBSET_REFL]) >>
  metis_tac[SUBSET_REFL,SUBSET_PSUBSET_TRANS]
QED

Theorem drx_min_collision_path:
  drs_min U (dra_collision atlas anchors) A /\
  MEM (x,v) anchors /\ MEM (y,w) anchors /\ v <> w /\
  drx_path (drx_active A atlas) x steps y ==>
  set (drx_grounds steps) = A
Proof
  rw[drx_path_grounds] >>
  `drx_explains atlas anchors steps` by metis_tac[drx_explains_def] >>
  metis_tac[drx_min_collision_exact,PSUBSET_DEF]
QED

(* Recover the pinned old rows named by the existing quotient diagnostic. *)
Definition drx_anchor_def:
  drx_anchor es anchors k v =
    FIND (λr. drp_rep es (FST r) = k /\ SND r = v) anchors
End

Triviality drx_found:
  !xs. FIND test xs = SOME a ==> MEM a xs /\ test a
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality drx_found_none:
  !xs. (FIND test xs = NONE) <=> !r. MEM r xs ==> ~test r
Proof Induct >- simp[FIND_thm] >> gen_tac >> Cases_on `test h` >> simp[FIND_thm] >> metis_tac[]
QED

Theorem drx_anchor_exact:
  (drx_anchor es anchors k v = NONE <=>
   ~?x. MEM (x,v) anchors /\ drp_rep es x = k) /\
  (drx_anchor es anchors k v = SOME (x,w) ==>
   MEM (x,w) anchors /\ w = v /\ drp_rep es x = k)
Proof
  conj_tac >- (simp[drx_anchor_def,drx_found_none,FORALL_PROD] >> metis_tac[]) >>
  rw[drx_anchor_def] >> drule drx_found >> simp[]
QED

Definition drx_conflict_def:
  drx_conflict rows anchors =
  let es = MAP FST rows in
  case drp_check es anchors of
    NONE => NONE
  | SOME (k,v,w) =>
    case (drx_anchor es anchors k v, drx_anchor es anchors k w) of
      (SOME left, SOME right) =>
        SOME (left,right,drx_route rows (FST left) (FST right))
    | _ => NONE
End

Theorem drx_conflict_sound:
  drx_conflict rows anchors = SOME ((x,v),(y,w),steps) ==>
  MEM (x,v) anchors /\ MEM (y,w) anchors /\ v <> w /\ drx_path rows x steps y
Proof
  rw[drx_conflict_def] >> BasicProvers.every_case_tac >> gvs[] >>
  imp_res_tac drp_bad_witness >> fs[drx_anchor_exact] >>
  metis_tac[drx_anchor_exact,drx_route_sound]
QED

Theorem drx_conflict_exact:
  (drx_conflict rows anchors = NONE) <=> drp_check (MAP FST rows) anchors = NONE
Proof
  rw[drx_conflict_def] >> BasicProvers.every_case_tac >> gvs[] >>
  imp_res_tac drp_bad_witness >> fs[drx_anchor_exact] >> metis_tac[]
QED

Theorem drx_find_simple:
  drx_find rows x y = SOME steps ==>
  ALL_DISTINCT (x :: MAP drx_target steps) /\ ALL_DISTINCT (MAP SND steps) /\
  LENGTH steps <= LENGTH rows
Proof
  Cases_on `drp_rep (MAP FST rows) x = drp_rep (MAP FST rows) y` >> simp[drx_find_def] >>
  strip_tac >> gvs[] >> simp[drx_route_distinct,drx_route_length] >>
  metis_tac[drx_route_simple,drx_vertices_def,ALL_DISTINCT]
QED

(* Diagnostic run at a concrete cut. The returned rows name both pinned
   values and retain the archived call bundle supporting each signed edge. *)
Definition drx_diagnose_def:
  drx_diagnose fs atlas anchors =
    drx_conflict (FILTER (λrow. dra_replay fs (SND row)) atlas) anchors
End

Theorem drx_diagnose_exact:
  dra_wf req atlas ==>
  (IS_SOME (drx_diagnose fs atlas anchors) <=> dra_collision atlas anchors (set fs))
Proof
  strip_tac >> simp[drx_diagnose_def,IS_SOME_EQ_NOT_NONE] >>
  simp[drx_conflict_exact,dra_collision_def] >>
  metis_tac[dra_native_views,dra_edges_def]
QED

Theorem drx_diagnose_receipt:
  dra_wf req atlas /\ drx_diagnose fs atlas anchors = SOME ((x,v),(y,w),steps) ==>
  MEM (x,v) anchors /\ MEM (y,w) anchors /\ v <> w /\
  drx_path atlas x steps y /\ set (drx_grounds steps) SUBSET set fs /\
  (!later. drx_path (FILTER (λrow. dra_replay later (SND row)) atlas) x steps y <=>
           set (drx_grounds steps) SUBSET set later) /\
  dra_collision atlas anchors (set (drx_grounds steps))
Proof
  simp[drx_diagnose_def] >> strip_tac >> drule drx_conflict_sound >> strip_tac >>
  qpat_x_assum `dra_wf _ _` (fn th => fs[MATCH_MP drx_path_native th]) >>
  metis_tac[drx_explains_def,drx_ground_collision,SUBSET_REFL]
QED
