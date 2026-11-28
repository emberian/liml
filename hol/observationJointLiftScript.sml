Theory observationJointLift
Ancestors observationLift observationPositions observationOrdinalTransport
          list rich_list option pair arithmetic sorting pred_set

(* A physical row binds all chart readings at one occurrence. Arity remains
   explicit even when a fiber has no rows. Repeated alternatives are legal. *)
Definition sjl_width_def:
  sjl_width n rows <=> EVERY (λrow. LENGTH (SND row) = n) rows
End

Definition sjl_project_def:
  sjl_project c rows = MAP (λrow. (FST row,EL c (SND row))) rows
End

Definition sjl_candidates_def:
  sjl_candidates source target i =
    case oEL i source of NONE => [] | SOME row => sopos_indices target (SND row)
End

Theorem sjl_select:
  oEL k (sjl_candidates source target i) = sot_lift source target i k
Proof simp[sjl_candidates_def,sot_lift_def] >> Cases_on `oEL i source` >> simp[oEL_THM]
QED

Theorem sjl_members:
  MEM j (sjl_candidates source target i) <=>
  i < LENGTH source /\ j < LENGTH target /\ SND (EL j target) = SND (EL i source)
Proof rw[sjl_candidates_def,oEL_THM,sopos_indices_mem]
QED

Theorem sjl_physical_order:
  SORTED $< (sjl_candidates source target i) /\ ALL_DISTINCT (sjl_candidates source target i)
Proof
  rw[sjl_candidates_def,oEL_THM,sopos_indices_sorted,sopos_indices_distinct]
QED

(* Selective projection forgets the unlisted coordinates. The algorithm
   filters the physical destination enumeration, so equal readings at two
   different ordinals remain two different choices. *)
Definition sjl_intersect_def:
  sjl_intersect coords source target i =
    if i < LENGTH source then
      FILTER (λj. EVERY (λc. EL c (SND (EL j target)) = EL c (SND (EL i source))) coords)
             (GENLIST I (LENGTH target))
    else []
End

Theorem sjl_coordinate_lift:
  (?k. sot_lift (sjl_project c source) (sjl_project c target) i k = SOME j) <=>
  i < LENGTH source /\ j < LENGTH target /\
  EL c (SND (EL j target)) = EL c (SND (EL i source))
Proof
  simp[sot_lift_relation,sjl_project_def] >>
  Cases_on `i < LENGTH source` >> Cases_on `j < LENGTH target` >> simp[EL_MAP]
QED

Theorem sjl_intersection_cell:
  MEM j (sjl_intersect coords source target i) <=>
  i < LENGTH source /\ j < LENGTH target /\
  !c. MEM c coords ==>
      ?k. sot_lift (sjl_project c source) (sjl_project c target) i k = SOME j
Proof
  rw[sjl_intersect_def,MEM_FILTER,MEM_GENLIST,EVERY_MEM,sjl_coordinate_lift] >>
  metis_tac[]
QED

Triviality sjl_width_at:
  sjl_width n rows /\ i < LENGTH rows ==> LENGTH (SND (EL i rows)) = n
Proof simp[sjl_width_def,EVERY_EL] >> metis_tac[]
QED

Triviality sjl_vector_eq:
  LENGTH x = n /\ LENGTH y = n ==>
  ((x = y) <=> EVERY (λc. EL c x = EL c y) (GENLIST I n))
Proof simp[Once LIST_EQ_REWRITE,EVERY_MEM,MEM_GENLIST] >> metis_tac[]
QED

Triviality sjl_filter_on:
  !xs. (!x. MEM x xs ==> (p x <=> q x)) ==> FILTER p xs = FILTER q xs
Proof Induct >> simp[] >> metis_tac[]
QED

Theorem sjl_intersect_all:
  sjl_width n source /\ sjl_width n target ==>
  sjl_intersect (GENLIST I n) source target i = sjl_candidates source target i
Proof
  rw[sjl_intersect_def,sjl_candidates_def,oEL_THM,sopos_indices_def] >>
  irule sjl_filter_on >> simp[MEM_GENLIST] >>
  metis_tac[sjl_width_at,sjl_vector_eq]
QED

Theorem sjl_coherent_lift:
  sjl_width n source /\ sjl_width n target ==>
  ((?k. sot_lift source target i k = SOME j) <=>
   i < LENGTH source /\ j < LENGTH target /\
   !c. c < n ==>
       ?k. sot_lift (sjl_project c source) (sjl_project c target) i k = SOME j)
Proof
  strip_tac >>
  `MEM j (sjl_intersect (GENLIST I n) source target i) <=>
   MEM j (sjl_candidates source target i)` by simp[sjl_intersect_all] >>
  fs[sjl_intersection_cell,sjl_members,sot_lift_relation,MEM_GENLIST] >>
  simp[sot_lift_relation] >> metis_tac[]
QED

(* The rank is taken among jointly matching destination occurrences. A
   coordinate's own rank can differ for each chart at the chosen row. *)
Theorem sjl_choice_rank:
  sjl_width n source /\ sjl_width n target ==>
  (oEL k (sjl_intersect (GENLIST I n) source target i) = SOME j <=>
   i < LENGTH source /\ j < LENGTH target /\ SND (EL j target) = SND (EL i source) /\
   k = LENGTH (FILTER (λr. SND r = SND (EL i source)) (TAKE j target)))
Proof simp[sjl_intersect_all,sjl_select,sot_lift_exact]
QED

Theorem sjl_add_charts:
  sjl_intersect (cs ++ ds) source target i =
  FILTER (λj. MEM j (sjl_intersect ds source target i)) (sjl_intersect cs source target i)
Proof
  rw[sjl_intersect_def,FILTER_FILTER] >> irule sjl_filter_on >>
  simp[MEM_GENLIST,MEM_FILTER] >> metis_tac[]
QED

Triviality sjl_first:
  IS_SOME (sot_lift source target i 0) <=>
  ?j k. sot_lift source target i k = SOME j
Proof
  rewrite_tac[GSYM sjl_select] >> Cases_on `sjl_candidates source target i` >>
  simp[oEL_THM] >> metis_tac[DECIDE ``0 < SUC n``]
QED

Theorem sjl_positive_cover:
  sjl_width n source /\ sjl_width n target ==>
  ((!i. i < LENGTH source ==> IS_SOME (sot_lift source target i 0)) <=>
   !i. i < LENGTH source ==> ?j. j < LENGTH target /\
       !c. c < n ==> ?k. sot_lift (sjl_project c source) (sjl_project c target) i k = SOME j)
Proof strip_tac >> simp[sjl_first] >> metis_tac[sjl_coherent_lift]
QED

(* A positive cover may reuse a destination. Matching each source row at
   its own joint occurrence rank gives distinct destinations exactly when
   every joint reading occurs often enough. *)
Theorem sjl_rank_cover:
  sjl_width n source /\ sjl_width n target ==>
  ((!i. i < LENGTH source ==>
      IS_SOME (oEL (sorank_at source i) (sjl_intersect (GENLIST I n) source target i))) <=>
   !v. sorank_count source v <= sorank_count target v)
Proof simp[sjl_intersect_all,sjl_select,GSYM sorank_lift_def,sorank_total]
QED

(* Each coordinate keeps its entire bag of readings, including multiplicity.
   The physical candidates keep their names and order. All four marginal
   readbacks are available, yet no row agrees in both coordinates. *)
Theorem sjl_crossed_marginals:
  let source = [(10,[0;0]);(20,[1;1])];
      target = [(10,[0;1]);(20,[1;0])] in
  sjl_width 2 source /\ sjl_width 2 target /\ MAP FST source = MAP FST target /\
  (!c. c < 2 ==>
       PERM (MAP SND (sjl_project c source)) (MAP SND (sjl_project c target)) /\
       !i. i < 2 ==> IS_SOME (sot_lift (sjl_project c source) (sjl_project c target) i 0)) /\
  (!i k. sot_lift source target i k = NONE)
Proof
  simp[LET_THM,sjl_width_def,sjl_project_def] >> conj_tac
  >- (rpt strip_tac >> `c = 0 \/ c = 1` by decide_tac >>
      gvs[PERM_SWAP_AT_FRONT] >>
      `i = 0 \/ i = 1` by decide_tac >> gvs[] >> EVAL_TAC) >>
  rpt gen_tac >>
  `i = 0 \/ i = 1 \/ ~(i < 2)` by decide_tac >>
  gvs[sot_lift_def,oEL_THM,sopos_indices_def] >> EVAL_TAC
QED

Theorem sjl_ranks_can_differ:
  let source = [(0,[1;1])]; target = [(4,[1;0]);(8,[1;1])] in
  sot_lift source target 0 0 = SOME 1 /\
  sot_lift (sjl_project 0 source) (sjl_project 0 target) 0 1 = SOME 1 /\
  sot_lift (sjl_project 1 source) (sjl_project 1 target) 0 0 = SOME 1
Proof EVAL_TAC
QED
