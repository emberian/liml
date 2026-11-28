Theory chartSafetyConsentExample
Ancestors chartSafetySurveyReduction chartSafetyGame chartSafetyArena
          chartSafetySurvey chartSafetyFixpoint observerFactorRepair observerFactor
          arithmetic list pair pred_set

(* The two occurrences of the middle warrant have distinct positions but the
   same word and reading. The target has two old questions and a third one
   whose direct consent can arrive later. Every position reads 7, while a
   client requests a particular target position. Charts fix the targets. *)
Definition sce_rows_def:
  sce_rows (names:num list) = MAP (λname. (name,7n)) names
End

Definition sce_source_def:
  sce_source = sce_rows [10]
End

Definition sce_middles_def:
  sce_middles = sce_rows [20;20]
End

Definition sce_targets_def:
  sce_targets = sce_rows [30;31;32]
End

Definition sce_direct_def:
  sce_direct fresh (i:num) (k:num) <=> k < 2 \/ fresh
End

Definition sce_consent_def:
  sce_consent pinned =
    ofr_extend (λ(j:num) (k:num). k < 2) (if pinned then {(0,2)} else {})
End

Definition sce_swap_def:
  sce_swap (j:num) = if j = 0 then 1 else if j = 1 then 0 else j
End

Theorem sce_rows_direct:
  k IN ofc_direct (sce_rows xs) (sce_rows ys) consent i <=>
  i < LENGTH xs /\ k < LENGTH ys /\ consent i k
Proof
  simp[ofc_direct_def,sce_rows_def] >> eq_tac >> strip_tac >> simp[EL_MAP]
QED

Theorem sce_offers:
  (j IN ofc_middle sce_source sce_middles (λi j. T) 0 <=> j < 2) /\
  (k IN ofc_direct sce_source sce_targets (sce_direct fresh) 0 <=>
   k < 3 /\ (k < 2 \/ fresh)) /\
  (k IN ofc_cover sce_source sce_middles sce_targets (λi j. T)
                       (sce_consent pinned) (sce_direct fresh) 0 j <=>
   j < 2 /\ k < 3 /\ (k < 2 \/ fresh) /\
   (k < 2 \/ (pinned /\ j = 0 /\ k = 2)))
Proof
  Cases_on `pinned` >>
  simp[sce_source_def,sce_middles_def,sce_targets_def,ofc_factor_witness,
       ofc_middle_def,sce_rows_direct,sce_direct_def,sce_consent_def,ofr_extend_def] >>
  metis_tac[]
QED

Theorem sce_old_exact:
  ofc_early sce_source sce_middles sce_targets (λi j. T)
    (sce_consent F) (sce_direct F) 0 = {0;1}
Proof
  simp[EXTENSION,ofc_early_def,sce_offers] >>
  metis_tac[DECIDE ``!n:num. n < 2 <=> n = 0 \/ n = 1``]
QED

Theorem sce_moving_chart:
  (!j. sce_swap (sce_swap j) = j) /\
  (!j. j < 2 ==> sce_swap j < 2 /\ sce_swap j <> j) /\
  (!j k. sce_consent F (sce_swap j) k <=> sce_consent F j k)
Proof
  simp[sce_swap_def,sce_consent_def,ofr_extend_def] >> rw[] >> decide_tac
QED

(* The two old questions keep all their witnesses after growth. Only the
   fresh question is missing. Adding the directed edge (0,2) makes the
   first commitment whole, and the swap no longer preserves consent. *)
Theorem sce_grown_exact:
  ofc_early sce_source sce_middles sce_targets (λi j. T)
    (sce_consent F) (sce_direct T) 0 = {} /\
  ofc_early sce_source sce_middles sce_targets (λi j. T)
    (sce_consent T) (sce_direct T) 0 = {0}
Proof
  simp[EXTENSION,ofc_early_def,sce_offers] >>
  metis_tac[DECIDE ``2n < 3 /\ ~(2n < 2) /\ !k. k < 3 ==> k < 2 \/ k = 2``,
            DECIDE ``0n < 2``]
QED

(* Consent must come from the named middle itself. Even arbitrary other
   grants cannot make it a total answer to the grown survey. *)
Theorem sce_grown_repair_edge:
  j IN ofc_early sce_source sce_middles sce_targets (λi j. T)
    (ofr_extend (sce_consent F) edges) (sce_direct T) 0 <=>
  j < 2 /\ (j,2) IN edges
Proof
  simp[ofr_early_repair,sce_offers,ofr_edges_def,IMAGE_SUBSET,SUBSET_DEF] >>
  metis_tac[DECIDE ``2n < 3 /\ ~(2n < 2) /\ !k. k < 3 ==> k < 2 \/ k = 2``]
QED

Theorem sce_edge_breaks_swap:
  sce_consent T 0 2 /\ ~sce_consent T (sce_swap 0) 2
Proof simp[sce_consent_def,ofr_extend_def,sce_swap_def]
QED

Theorem sce_swap_preserves_middle:
  j < 2 ==> EL (sce_swap j) sce_middles = EL j sce_middles
Proof
  strip_tac >> `j = 0 \/ j = 1` by decide_tac >>
  gvs[sce_rows_def,sce_middles_def,sce_swap_def]
QED

(* A stored origin pins position 0. Without that origin the swap is still
   admissible exactly when it preserves every directed second-leg consent. *)
Definition sce_chart_def:
  sce_chart named pinned <=>
    ~named /\ !j k. sce_consent pinned (sce_swap j) k <=> sce_consent pinned j k
End

Definition sce_fixed_def:
  sce_fixed named pinned j <=> (sce_chart named pinned ==> sce_swap j = j)
End

Theorem sce_chart_exact:
  sce_chart named pinned <=> ~named /\ ~pinned
Proof
  Cases_on `pinned` >>
  simp[sce_chart_def,sce_moving_chart] >> metis_tac[sce_edge_breaks_swap]
QED

Triviality sce_fixed_table:
  sce_fixed named pinned = (λj. (~named /\ ~pinned) ==> sce_swap j = j)
Proof simp[FUN_EQ_THM,sce_fixed_def,sce_chart_exact]
QED

Definition sce_first_def:
  sce_first j <=> j IN ofc_middle sce_source sce_middles (λi j. T) 0
End

Definition sce_end_def:
  sce_end fresh k <=> k IN ofc_direct sce_source sce_targets (sce_direct fresh) 0
End

Definition sce_route_def:
  sce_route fresh pinned j k <=> k IN ofc_cover sce_source sce_middles sce_targets
    (λi j. T) (sce_consent pinned) (sce_direct fresh) 0 j
End

Triviality sce_port_tables:
  sce_first = (λj. j < 2) /\
  sce_end fresh = (λk. k < 3 /\ (k < 2 \/ fresh)) /\
  sce_route fresh pinned = (λj k. j < 2 /\ k < 3 /\ (k < 2 \/ fresh) /\
       (k < 2 \/ pinned /\ j = 0 /\ k = 2))
Proof simp[FUN_EQ_THM,sce_first_def,sce_end_def,sce_route_def,sce_offers]
QED

Definition sce_game_def:
  sce_game named fresh pinned = csu_game 2 3 sce_first (sce_end fresh)
    (sce_route fresh pinned) (sce_fixed named pinned)
End

Triviality sce_game_table:
  sce_game named fresh pinned = csu_game 2 3 (λj. j < 2)
    (λk. k < 3 /\ (k < 2 \/ fresh))
    (λj k. j < 2 /\ k < 3 /\ (k < 2 \/ fresh) /\
       (k < 2 \/ pinned /\ j = 0 /\ k = 2))
    (λj. (~named /\ ~pinned) ==> sce_swap j = j)
Proof simp[sce_game_def,sce_port_tables,sce_fixed_table]
QED

(* Every old reply has a route through either commitment. The unpinned
   resident can answer forever once committed, yet cannot select a name.
   Recording the origin admits a choice in the otherwise identical arena. *)
Theorem sce_old_regions:
  cs_solve (sce_game F F F) = [1;2;3] /\
  cs_solve (sce_game T F F) = [0;1;2;3]
Proof rewrite_tac[sce_game_table] >> EVAL_TAC
QED

(* Freeze the origin so the only obstruction is the new challenge 2.
   Round one deletes refusal (4), round two the committed states (1,2),
   and round three the resident selection (0). Success (3) is permanent. *)
Theorem sce_uncovered_rounds:
  MAP (cs_round (sce_game T T F)) [0;1;2;3] =
    [[0;1;2;3;4]; [0;1;2;3]; [0;3]; [3]] /\
  cs_solve (sce_game T T F) = [3]
Proof rewrite_tac[sce_game_table] >> EVAL_TAC
QED

(* The directed edge distinguishes its source, so this recovery does not
   require the resident to remember the origin separately. *)
Theorem sce_granted_strategy:
  cs_solve (sce_game F T T) = [0;1;3] /\
  cs_pick (sce_game F T T) (cs_solve (sce_game F T T)) 0 = SOME (0,[1])
Proof rewrite_tac[sce_game_table] >> EVAL_TAC
QED

(* The chart fixes the selection site, exchanges the two resident actions
   there and exchanges the waiting states. Each waiting site has four slots
   (close, old, old, fresh), all of which retain their public names. *)
Definition sce_generator_def:
  sce_generator = [CGEdge 0 0 [1;0];
    CGEdge 1 2 [0;1;2;3]; CGEdge 2 1 [0;1;2;3]; CGEdge 3 3 []; CGEdge 4 4 []]
End

Definition sce_charts_def:
  sce_charts named pinned = if sce_chart named pinned then [sce_generator] else []
End

Definition sce_raw_def:
  sce_raw fresh pinned = csur_table 2 3 sce_first (sce_end fresh) (sce_route fresh pinned)
End

Theorem sce_checked_chart:
  cg_wellformed (sce_raw fresh pinned) (sce_charts named pinned) /\
  ~cg_wellformed (sce_raw T T) [sce_generator]
Proof
  Cases_on `named` >> Cases_on `fresh` >> Cases_on `pinned` >>
  simp[sce_raw_def,sce_port_tables,sce_charts_def,sce_chart_exact] >> EVAL_TAC
QED

Theorem sce_checked_reduction:
  cg_reduce (sce_raw fresh pinned) (sce_charts named pinned) = sce_game named fresh pinned
Proof
  Cases_on `named` >> Cases_on `fresh` >> Cases_on `pinned` >>
  rewrite_tac[sce_game_table,sce_raw_def,sce_port_tables,sce_charts_def,sce_chart_exact] >>
  EVAL_TAC
QED

(* The certificates state the entire winning region, resident choices, and
   least loss round at every losing site. The swap alone defeats selection
   at round one. The uncovered challenge propagates across three rounds. *)
Theorem sce_checked_certificates:
  cg_check (sce_raw F F) (sce_charts F F) [1;2;3] [] [(0,1);(4,1)] /\
  cg_check (sce_raw T F) (sce_charts T F) [3] [] [(0,3);(1,2);(2,2);(4,1)] /\
  cg_check (sce_raw T T) (sce_charts F T) [0;1;3] [(0,0)] [(2,2);(4,1)]
Proof
  rewrite_tac[sce_raw_def,sce_port_tables,sce_charts_def,sce_chart_exact] >> EVAL_TAC
QED
