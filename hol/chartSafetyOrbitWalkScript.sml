Theory chartSafetyOrbitWalk
Ancestors
  chartSafetyOrbit dependentRepairPath dependentRepairComposition relation list pair option

(* A portable certificate lists the successive lifted vertices. Checking it
   only reads the supplied graph, the origin and the chart projection. *)
Definition csw_walk_def:
  (csw_walk edges x [] y <=> x = y) /\
  (csw_walk edges x (v::rest) y <=> cso_step edges x v /\ csw_walk edges v rest y)
End

Definition csw_verify_def:
  csw_verify project edges x (y,hops) <=>
    y <> x /\ project y = project x /\ csw_walk edges x hops y
End

Theorem csw_walk_reached:
  !hops x. csw_walk edges x hops y ==> RTC (cso_step edges) x y
Proof Induct >> simp[csw_walk_def] >> metis_tac[RTC_RULES]
QED

Triviality csw_rep_invariant:
  !x y. RTC (cso_step edges) x y ==> drp_rep edges x = drp_rep edges y
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[cso_step_def] >>
  metis_tac[drp_rep_law,drp_law_def]
QED

(* Tags are unit because the published witness carries vertices. The
   router can traverse an original directed row in either direction. *)
Definition csw_rows_def:
  csw_rows (edges : (num # num) list) = MAP (λe. (e,())) edges
End

Triviality csw_rows_edges[simp]:
  MAP FST (csw_rows edges) = edges
Proof Induct_on `edges` >> simp[csw_rows_def] >> fs[csw_rows_def]
QED

Triviality csw_signed_step:
  MEM (SND st) (csw_rows edges) ==>
  cso_step edges (drx_source st) (drx_target st)
Proof
  PairCases_on `st` >> Cases_on `st0` >>
  simp[csw_rows_def,MEM_MAP,drx_source_def,drx_target_def,cso_step_def] >> metis_tac[]
QED

Triviality csw_forget_signs:
  !steps x. drx_path (csw_rows edges) x steps y ==>
            csw_walk edges x (MAP drx_target steps) y
Proof
  Induct >> simp[drx_path_def,csw_walk_def] >> metis_tac[csw_signed_step]
QED

Theorem csw_orbit_quotient:
  MEM y (cso_orbit edges x) <=> drp_rep edges x = drp_rep edges y
Proof
  simp[cso_reachable] >> eq_tac >- metis_tac[csw_rep_invariant] >>
  strip_tac >>
  `drp_rep (MAP FST (csw_rows edges)) x = drp_rep (MAP FST (csw_rows edges)) y`
    by simp[] >>
  drule drx_route_sound >> metis_tac[csw_forget_signs,csw_walk_reached]
QED

Definition csw_route_def:
  csw_route edges x y = MAP drx_target (drx_route (csw_rows edges) x y)
End

Theorem csw_route_exact:
  RTC (cso_step edges) x y <=> csw_walk edges x (csw_route edges x y) y
Proof
  eq_tac >- (strip_tac >> drule csw_rep_invariant >>
    simp[csw_route_def] >> metis_tac[csw_rows_edges,drx_route_sound,csw_forget_signs]) >>
  metis_tac[csw_walk_reached]
QED

Theorem csw_route_simple:
  RTC (cso_step edges) x y ==>
  ALL_DISTINCT (x::csw_route edges x y) /\ LENGTH (csw_route edges x y) <= LENGTH edges
Proof
  strip_tac >>
  `drp_rep (MAP FST (csw_rows edges)) x = drp_rep (MAP FST (csw_rows edges)) y`
    by simp[csw_rep_invariant] >>
  drule drx_route_length >> drule drx_route_simple >>
  simp[drx_vertices_def,csw_route_def,csw_rows_def]
QED

Definition csw_report_def:
  csw_report project edges x =
    OPTION_MAP (λy. (y,csw_route edges x y))
      (FIND (λy. y <> x /\ project y = project x) (cso_orbit edges x))
End

Triviality csw_no_find:
  !xs. FIND p xs = NONE <=> !v. MEM v xs ==> ~p v
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Triviality csw_found:
  !xs. FIND p xs = SOME v ==> MEM v xs /\ p v
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem csw_report_none:
  csw_report project edges x = NONE <=> cso_fixed project edges x
Proof
  simp[csw_report_def,cso_fixed_def,EVERY_MEM,csw_no_find] >> metis_tac[]
QED

Theorem csw_report_sound:
  csw_report project edges x = SOME (y,hops) ==>
  csw_verify project edges x (y,hops) /\
  ALL_DISTINCT (x::hops) /\ LENGTH hops <= LENGTH edges
Proof
  simp[csw_report_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[] >>
  imp_res_tac csw_found >> gvs[cso_reachable,csw_verify_def] >>
  drule csw_route_simple >> simp[GSYM csw_route_exact]
QED

Theorem csw_negative_certificate:
  ~cso_fixed project edges x <=> ?cert. csw_verify project edges x cert
Proof
  eq_tac
  >- (Cases_on `csw_report project edges x` >> gvs[csw_report_none] >>
      PairCases_on `x'` >> metis_tac[csw_report_sound]) >>
  simp[EXISTS_PROD,csw_verify_def,cso_fixed_def,EVERY_MEM,cso_reachable] >>
  metis_tac[csw_walk_reached]
QED

(* An inverse row is needed to traverse 1 -> 2. Both ends project to
   zero; the interior vertex projects to one. *)
Theorem csw_reversed_seam:
  csw_report (λn. n MOD 2) [(0,1);(2,1)] 0 = SOME (2,[1;2]) /\
  csw_verify (λn. n MOD 2) [(0,1);(2,1)] 0 (2,[1;2]) /\
  ~csw_verify (λn. n MOD 2) [(0,1);(2,1)] 0 (2,[2])
Proof EVAL_TAC
QED

(* Two partial charts carry the sole reached action at state 0 to different
   actions at state 1. Returning to the origin fixes it. Starting at action
   2 instead, the reverse first row and forward second row reach action 3. *)
Theorem csw_fixed_origin_incoherent_fiber:
  let edges = [(0n,2n);(0,3)]; project = λv. v DIV 2 in
    cso_fixed project edges 0 /\ ~cso_coherent project edges 0 /\
    csw_walk edges 0 [2] 2 /\ csw_walk edges 0 [3] 3 /\
    csw_verify project edges 2 (3,[0;3])
Proof EVAL_TAC
QED
