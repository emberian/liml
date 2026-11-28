Theory observationPlanOptimality
Ancestors observationPlanLowerComplete observationPlanLower observationPlanCheck sectionRouteStrategy list rich_list option pair arithmetic

(* A terminal commits to its first recorded common rank. Zero is the
   refusal answer, so rank zero itself is represented by SUC 0. *)
Definition opo_reply_def:
  opo_reply [] = 0 /\ opo_reply (r::rs) = SUC r
End

(* Unfold shared node identifiers only in the specification. Native
   execution keeps the DAG, and charges the keys on the realized path. *)
Definition opo_tree_def:
  opo_tree 0 nodes id = SRSEmpty /\
  opo_tree (SUC k) nodes id =
    case oEL id nodes of NONE => SRSEmpty
    | SOME (OPLeaf ranks) => SRSStop (opo_reply ranks)
    | SOME (OPAsk c no yes) => SRSAsk c (opo_tree k nodes no) (opo_tree k nodes yes)
End

Theorem opo_walk_trace:
  !k id leaf trace ranks.
  op_walk k nodes id w = SOME (leaf,trace) /\ oEL leaf nodes = SOME (OPLeaf ranks) ==>
  srs_walk op_bit w (opo_tree k nodes id) = (MAP FST trace,SOME (opo_reply ranks))
Proof
  Induct >- simp[op_walk_def] >>
  rpt gen_tac >> Cases_on `oEL id nodes` >> simp[op_walk_def,opo_tree_def] >>
  Cases_on `x` >> simp[srs_walk_def,LET_THM,OPTION_MAP_EQ_SOME,EXISTS_PROD,op_prepend_def]
  >- (strip_tac >> gvs[]) >>
  Cases_on `op_bit n w` >> simp[] >> rpt strip_tac >> gvs[] >>
  metis_tac[FST,SND]
QED

Triviality opo_reply_admitted:
  oEL w rows = SOME row /\ (ranks = [] ==> row = []) /\ EVERY (λr. MEM r row) ranks ==>
  MEM (opo_reply ranks) (0::MAP SUC (FLAT rows)) /\ opl_legal rows w (opo_reply ranks)
Proof
  Cases_on `ranks` >> simp[opo_reply_def,opl_legal_def,opl_row_def,MEM_MAP,MEM_FLAT] >>
  rpt strip_tac >> fs[opl_row_def] >> metis_tac[MEM_EL,oEL_EQ_EL]
QED

Theorem opo_report_wins:
  op_report_partial n rows present nodes root depth = SOME report ==>
  srs_wins depth op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows))
    present (opo_tree (LENGTH nodes) nodes root)
Proof
  strip_tac >> rewrite_tac[srs_wins_paths] >> gen_tac >> strip_tac >>
  drule_all op_report_world >> strip_tac >>
  `?i. oEL i present = SOME w` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  `LENGTH trace <= depth` by metis_tac[op_report_at,SOME_11,PAIR_EQ] >>
  `op_shape n 0 nodes /\ root < LENGTH nodes` by fs[op_report_partial_exact] >>
  `EVERY (λ(c,b). c < n) trace` by metis_tac[op_run_total,SOME_11,PAIR_EQ] >>
  `srs_walk op_bit w (opo_tree (LENGTH nodes) nodes root) =
     (MAP FST trace,SOME (opo_reply ranks))` by metis_tac[opo_walk_trace,op_run_def] >>
  `MEM (opo_reply ranks) (0::MAP SUC (FLAT rows)) /\ opl_legal rows w (opo_reply ranks)`
    by metis_tac[opo_reply_admitted] >>
  gvs[EVERY_MEM,MEM_MAP,MEM_COUNT_LIST,EXISTS_PROD,FORALL_PROD] >> metis_tac[]
QED

Theorem opo_partial_minimum:
  op_report_partial n rows present nodes root depth = SOME report /\
  opl_check_partial n rows present depth cert ==>
  srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows)) present = SOME depth
Proof
  strip_tac >>
  `?k. srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows)) present = SOME k /\
       k <= depth` by metis_tac[srs_cost_within,srs_bounded_exact,opo_report_wins] >>
  `?t. srs_wins k op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows)) present t`
    by metis_tac[srs_cost_within,srs_bounded_exact,LESS_EQ_REFL] >>
  metis_tac[opl_partial_lower,LESS_EQUAL_ANTISYM]
QED

Theorem opo_full_minimum:
  op_report n rows nodes root depth = SOME report /\ opl_check n rows depth cert ==>
  srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows))
    (COUNT_LIST (LENGTH rows)) = SOME depth
Proof metis_tac[opo_partial_minimum,op_report_def,opl_check_def]
QED

Triviality opo_report_domain:
  op_report_partial n rows present nodes root depth = SOME report ==>
  LENGTH rows = 2 ** n /\ opl_allowed n present
Proof
  strip_tac >>
  `LENGTH rows = 2 ** n /\ op_increasing present` by fs[op_report_partial_exact] >>
  simp[opl_allowed_def,EVERY_MEM] >> rpt strip_tac >>
  drule_all op_report_world >> strip_tac >> fs[oEL_EQ_EL]
QED

(* Once the native DAG itself is accepted, the existence of an independently
   verifiable lower certificate characterizes its optimality in both directions. *)
Theorem opo_partial_certificate_exact:
  op_report_partial n rows present nodes root depth = SOME report ==>
  ((?cert. opl_check_partial n rows present depth cert) <=>
    srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows)) present = SOME depth)
Proof
  strip_tac >> eq_tac >- metis_tac[opo_partial_minimum] >>
  drule opo_report_domain >> strip_tac >> Cases_on `depth`
  >- (strip_tac >> qexists_tac `[]` >> simp[opl_check_partial_def]) >>
  strip_tac >> rename1 `SOME (SUC d)` >>
  `srs_solve d op_bit (opl_legal rows) (COUNT_LIST n) (opl_answers rows) present = NONE`
    by (CCONTR_TAC >>
        `?k. srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (opl_answers rows) present = SOME k /\
             k <= d` by metis_tac[srs_cost_within] >> gvs[opl_answers_def]) >>
  metis_tac[opl_partial_complete]
QED
