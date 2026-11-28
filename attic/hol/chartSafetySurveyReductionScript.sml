Theory chartSafetySurveyReduction
Ancestors chartSafetyArena chartSafetyGame chartSafetySurvey list rich_list arithmetic pair

(* The callback can always close. The grant on physical slot SUC k is
   the direct permission for endpoint k. Its result names the same waiting
   commitment on success and the refusal state on failure. *)
Definition csur_callback_def:
  csur_callback m n first direct cover j =
    CGNode 2 (first j) (CGMove T [SUC m] ::
      GENLIST (λk. CGMove (direct k)
        [if cover j k then SUC j else SUC (SUC m)]) n)
End

Definition csur_table_def:
  csur_table m n first direct cover =
    CGNode 3 T (GENLIST (λj. CGMove (first j) [SUC j]) m) ::
    (GENLIST (csur_callback m n first direct cover) m ++
       [CGNode 1 T []; CGNode 0 F []])
End

Theorem csur_length[simp]:
  LENGTH (csur_table m n first direct cover) = SUC (SUC (SUC m))
Proof simp[csur_table_def]
QED

Theorem csur_ready_node[simp]:
  EL 0 (csur_table m n first direct cover) =
    CGNode 3 T (GENLIST (λj. CGMove (first j) [SUC j]) m)
Proof simp[csur_table_def]
QED

Theorem csur_await_node[simp]:
  j < m ==> EL (SUC j) (csur_table m n first direct cover) =
    csur_callback m n first direct cover j
Proof simp[csur_table_def,EL_APPEND_EQN,EL_GENLIST]
QED

Theorem csur_terminal_nodes[simp]:
  EL (SUC m) (csur_table m n first direct cover) = CGNode 1 T [] /\
  EL (SUC (SUC m)) (csur_table m n first direct cover) = CGNode 0 F []
Proof simp[csur_table_def,EL_APPEND_EQN]
QED

Theorem csur_ready_kind:
  i < LENGTH (csur_table m n first direct cover) ==>
  (cg_kind (EL i (csur_table m n first direct cover)) = 3 <=> i = 0)
Proof
  Cases_on `i` >> simp[cg_kind_def] >> strip_tac >>
  Cases_on `n' < m` >- simp[csur_callback_def,cg_kind_def] >>
  `n' = m \/ n' = SUC m` by decide_tac >> gvs[cg_kind_def]
QED

Theorem csur_root_isolated:
  cg_wellformed (csur_table m n first direct cover) charts /\
  MEM gen charts /\ MEM (CGEdge s t perm) gen ==> (s = 0 <=> t = 0)
Proof
  simp[cg_wellformed_def,cg_generator_ok_def,EVERY_MEM] >> strip_tac >>
  `cg_row_ok (csur_table m n first direct cover) gen (CGEdge s t perm)`
    by metis_tac[] >>
  fs[cg_row_ok_def,LET_THM,cg_nth_el] >>
  metis_tac[csur_ready_kind,csur_length,cg_nth_el]
QED

(* Filtering the grants retains the original slot numbers. A callback's
   close move shifts the other ordinals but preserves their target order. *)
Triviality csur_available:
  cg_available (GENLIST (λi. CGMove (allow i) [dest i]) slotsN) =
    MAP (λi. (i,[dest i])) (FILTER allow (GENLIST I slotsN))
Proof
  simp[cg_available_def,COUNT_LIST_GENLIST] >> irule MAP_CONG >>
  simp[FILTER_EQ,MEM_GENLIST,MEM_FILTER,cg_nth_el,cg_consent_def,cg_targets_def]
QED

Triviality csur_close:
  MAP SND (cg_available (CGMove T [done] :: rest)) = [done] :: MAP SND (cg_available rest)
Proof
  simp[cg_available_def,COUNT_LIST_def,FILTER_MAP,MAP_MAP_o,combinTheory.o_DEF,
       cg_nth_def,cg_consent_def,cg_targets_def]
QED

Triviality csur_single_targets:
  !ls. FLAT (MAP (λi. [dest i]) ls) = MAP dest ls
Proof Induct >> simp[]
QED

Triviality csur_select_reduced:
  FILTER (λ(a,ys). fixed a) (cg_available (GENLIST (λj. CGMove (first j) [SUC j]) m)) =
    MAP (λj. (j,[SUC j])) (FILTER (λj. first j /\ fixed j) (GENLIST I m))
Proof simp[csur_available,FILTER_MAP,FILTER_FILTER,combinTheory.o_DEF,CONJ_COMM]
QED

Triviality csur_callback_targets:
  FLAT (MAP SND (cg_available (CGMove T [done] ::
    GENLIST (λi. CGMove (direct i) [dest i]) n))) =
    done :: MAP dest (FILTER direct (GENLIST I n))
Proof simp[csur_close,csur_available,MAP_MAP_o,combinTheory.o_DEF,csur_single_targets]
QED

(* This equality is executable even for unchecked chart packets. The
   solution checker separately requires cg_wellformed before acceptance. *)
Theorem csur_reduction:
  cg_reduce (csur_table m n first direct cover) charts =
    csu_game m n first direct cover (cg_stable (csur_table m n first direct cover) charts 0)
Proof
  rewrite_tac[Once LIST_EQ_REWRITE] >> simp[] >> rpt strip_tac >>
  Cases_on `x`
  >- simp[cg_reduce_el,cg_reduce_at_def,oEL_THM,csu_select_def,csur_select_reduced] >>
  Cases_on `n' < m`
  >- (Cases_on `first n'` >>
      simp[cg_reduce_el,cg_reduce_at_def,oEL_THM,csur_callback_def,csu_await_def,
           csur_callback_targets]) >>
  `n' = m \/ n' = SUC m` by decide_tac >>
  gvs[cg_reduce_el,cg_reduce_at_def,oEL_THM]
QED

Theorem csur_ready_iff:
  MEM 0 (cs_solve (cg_reduce (csur_table m n first direct cover) charts)) <=>
  ?j. j < m /\ first j /\ cg_stable (csur_table m n first direct cover) charts 0 j /\
      !k. k < n /\ direct k ==> cover j k
Proof simp[csur_reduction,csu_ready_iff]
QED

Theorem csur_await_iff:
  j < m ==>
  (MEM (SUC j) (cs_solve (cg_reduce (csur_table m n first direct cover) charts)) <=>
   first j /\ !k. k < n /\ direct k ==> cover j k)
Proof simp[csur_reduction,csu_await_iff]
QED

Theorem csur_checked_region:
  cg_check (csur_table m n first direct cover) charts winning policy ranks ==>
  ((MEM 0 winning <=>
    ?j. j < m /\ first j /\ cg_stable (csur_table m n first direct cover) charts 0 j /\
        !k. k < n /\ direct k ==> cover j k) /\
   (!j. j < m ==> (MEM (SUC j) winning <=>
        first j /\ !k. k < n /\ direct k ==> cover j k)))
Proof
  simp[cg_check_def,cg_solution_exact] >> strip_tac >>
  gvs[csur_ready_iff,csur_await_iff]
QED
