Theory chartSafetySurveyStabilizer
Ancestors chartSafetySurveyReduction chartSafetyGame chartSafetyArena chartSafetyOrbit
          relation rich_list list arithmetic pair

(* Rigidity of a root action can be checked on individual generator rows if
   the state itself is isolated by the charts. Each root row is injective,
   so an incoming edge cannot move the action when the outgoing edge fixes it. *)
Triviality csus_unpack_zero:
  j < w /\ a < w /\ j = s * w + a ==> s = 0 /\ a = j
Proof
  strip_tac >>
  `(s * w + a) DIV w = s` by simp[DIV_MULT] >>
  `j DIV w = 0` by simp[LESS_DIV_EQ_ZERO] >> gvs[]
QED

Triviality csus_stay:
  (!v. R u v ==> v = u) ==> !v. RTC R u v ==> v = u
Proof
  strip_tac >> qspecl_then [`R`,`λv. v = u`,`u`] mp_tac RTC_ALT_RIGHT_INDUCT >> simp[]
QED

Triviality csus_packed_row:
  j < w /\ a < w /\ EL a p < w /\ (s = 0 <=> t = 0) /\
  (s = 0 ==> EL j p = j /\ (EL a p = EL j p ==> a = j)) ==>
  ((s*w+a = j ==> t*w+EL a p = j) /\ (t*w+EL a p = j ==> s*w+a = j))
Proof
  strip_tac >> conj_tac >> strip_tac >>
  metis_tac[csus_unpack_zero,MULT_CLAUSES,ADD_CLAUSES]
QED

Triviality csus_edge_rigid:
  cg_wellformed states charts /\ 0 < LENGTH states /\
  j < LENGTH (cg_moves (EL 0 states)) /\
  (!gen s t p. MEM gen charts /\ MEM (CGEdge s t p) gen ==> (s = 0 <=> t = 0)) /\
  (!gen p. MEM gen charts /\ MEM (CGEdge 0 0 p) gen ==> EL j p = j) /\
  MEM (x,y) (cg_edges states charts) ==>
  (x = j <=> y = j)
Proof
  strip_tac >>
  qpat_x_assum `MEM (x,y) _` (strip_assume_tac o REWRITE_RULE [cg_edges_exact]) >>
  drule_all cg_row_bounds >> strip_tac >>
  drule_all cg_row_permutation >> strip_tac >>
  `LENGTH (cg_moves (EL s states)) < cg_width states /\
   LENGTH (cg_moves (EL t states)) < cg_width states /\
   LENGTH (cg_moves (EL 0 states)) < cg_width states`
    by simp[cg_width_bound] >>
  `j < cg_width states /\ a < cg_width states /\ EL a p < cg_width states`
    by (qpat_x_assum `!i. i < LENGTH p ==> EL i p < _` (qspec_then `a` mp_tac) >> decide_tac) >>
  `(s = 0 <=> t = 0)` by metis_tac[] >>
  `s = 0 ==> EL j p = j /\ (EL a p = EL j p ==> a = j)`
    by (strip_tac >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`w` |-> `cg_width states`] csus_packed_row) >> simp[]
QED

Triviality csus_root_row:
  cg_wellformed states charts /\ 0 < LENGTH states /\
  j < LENGTH (cg_moves (EL 0 states)) /\ MEM gen charts /\ MEM (CGEdge 0 0 p) gen ==>
  (EL j p) DIV cg_width states = j DIV cg_width states /\
  cso_step (cg_edges states charts) j (EL j p)
Proof
  strip_tac >> drule_all cg_row_permutation >> strip_tac >>
  `LENGTH (cg_moves (EL 0 states)) < cg_width states` by simp[cg_width_bound] >>
  `j < LENGTH p` by decide_tac >>
  `EL j p < LENGTH (cg_moves (EL 0 states))`
    by (qpat_x_assum `!a. a < LENGTH p ==> EL a p < _` (qspec_then `j` mp_tac) >>
        asm_rewrite_tac[]) >>
  `j < cg_width states /\ EL j p < cg_width states` by decide_tac >>
  simp[LESS_DIV_EQ_ZERO,cso_step_def] >> disj1_tac >>
  rewrite_tac[cg_edges_exact] >> qexistsl_tac [`gen`,`0`,`0`,`p`,`j`] >>
  asm_rewrite_tac[MULT_CLAUSES,ADD_CLAUSES]
QED

Theorem csus_isolated_root:
  cg_wellformed states charts /\ 0 < LENGTH states /\
  j < LENGTH (cg_moves (EL 0 states)) /\
  (!gen s t p. MEM gen charts /\ MEM (CGEdge s t p) gen ==> (s = 0 <=> t = 0)) ==>
  (cso_coherent (λv. v DIV cg_width states) (cg_edges states charts) j <=>
   !gen p. MEM gen charts /\ MEM (CGEdge 0 0 p) gen ==> EL j p = j)
Proof
  strip_tac >> eq_tac
  >- (rewrite_tac[cso_coherent_exact] >> rpt strip_tac >>
      drule_all csus_root_row >> strip_tac >>
      qpat_x_assum `!u v. _` (qspecl_then [`EL j p`,`j`] mp_tac) >>
      asm_rewrite_tac[RTC_REFL] >> metis_tac[RTC_SINGLE]) >>
  strip_tac >>
  `!v. cso_step (cg_edges states charts) j v ==> v = j`
    by (rw[cso_step_def] >> drule_all csus_edge_rigid >> simp[]) >>
  drule csus_stay >> rewrite_tac[cso_coherent_exact] >> metis_tac[]
QED

(* The survey has a single state of resident-choice kind. Each generator
   containing this state thus acts on its own fiber of middle positions. *)
Theorem csus_survey_generators:
  cg_wellformed (csur_table m n first direct cover) charts /\ j < m ==>
  (cg_stable (csur_table m n first direct cover) charts 0 j <=>
   !gen p. MEM gen charts /\ MEM (CGEdge 0 0 p) gen ==> EL j p = j)
Proof
  strip_tac >> simp[cg_stable_def] >> irule csus_isolated_root >>
  simp[cg_moves_def] >> metis_tac[csur_root_isolated]
QED

(* The checked packet resolves the ready and callback tests using only the
   entered permissions, generating permutations and coverage relation. *)
Theorem csus_checked_region:
  cg_check (csur_table m n first direct cover) charts winning policy ranks ==>
  ((MEM 0 winning <=>
    ?j. j < m /\ first j /\
        (!gen p. MEM gen charts /\ MEM (CGEdge 0 0 p) gen ==> EL j p = j) /\
        !k. k < n /\ direct k ==> cover j k) /\
   (!j. j < m ==> (MEM (SUC j) winning <=>
        first j /\ !k. k < n /\ direct k ==> cover j k)))
Proof
  strip_tac >> drule csur_checked_region >> strip_tac >>
  `cg_wellformed (csur_table m n first direct cover) charts`
    by fs[cg_check_def,cg_solution_exact] >>
  conj_tac >- metis_tac[csus_survey_generators] >> asm_rewrite_tac[]
QED
