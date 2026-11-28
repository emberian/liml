Theory observationPlanCheck
Ancestors list rich_list arithmetic option pair combin

Datatype:
  op_node = OPLeaf (num list) | OPAsk num num num
End

Definition op_bit_def:
  op_bit column world <=> (world DIV (2 ** column)) MOD 2 = 1
End

Definition op_shape_def:
  (op_shape n i [] <=> T) /\
  (op_shape n i (OPLeaf rows::ns) <=> op_shape n (SUC i) ns) /\
  (op_shape n i (OPAsk col no yes::ns) <=>
     col < n /\ no < i /\ yes < i /\ op_shape n (SUC i) ns)
End

Definition op_prepend_def:
  op_prepend col b (leaf,trace) = (leaf,(col,b)::trace)
End

(* The fuel counts visited nodes. A leaf takes a visit and records no read. *)
Definition op_walk_def:
  op_walk 0 nodes id world = NONE /\
  op_walk (SUC k) nodes id world =
    case oEL id nodes of
      NONE => NONE
    | SOME (OPLeaf rows) => SOME (id,[])
    | SOME (OPAsk col no yes) =>
        let b = op_bit col world in
          OPTION_MAP (op_prepend col b)
            (op_walk k nodes (if b then yes else no) world)
End

Definition op_run_def:
  op_run nodes root world = op_walk (LENGTH nodes) nodes root world
End

Definition op_agree_def:
  op_agree trace world <=> EVERY (λ(col,b). op_bit col world = b) trace
End

Theorem op_shape_edge:
  !nodes i j col no yes. op_shape n i nodes /\ oEL j nodes = SOME (OPAsk col no yes) ==>
    col < n /\ no < i + j /\ yes < i + j
Proof
  Induct >> simp[oEL_def] >> Cases >> Cases_on `j` >>
  simp[oEL_def,op_shape_def,ADD_CLAUSES] >> rpt gen_tac >> strip_tac >>
  rename1 `oEL j nodes = SOME (OPAsk col no yes)` >>
  first_x_assum (qspecl_then [`SUC i`,`j`,`col`,`no`,`yes`] mp_tac) >>
  simp[ADD_CLAUSES]
QED

Inductive op_path:
  (!id rows. oEL id nodes = SOME (OPLeaf rows) ==> op_path nodes w id id []) /\
  (!id c no yes b leaf tr.
     oEL id nodes = SOME (OPAsk c no yes) /\ b = op_bit c w /\
     op_path nodes w (if b then yes else no) leaf tr ==>
       op_path nodes w id leaf ((c,b)::tr))
End

Theorem op_walk_path:
  !k id leaf tr. op_walk k nodes id w = SOME (leaf,tr) <=>
     op_path nodes w id leaf tr /\ LENGTH tr < k
Proof
  Induct >- simp[op_walk_def] >> rpt gen_tac >>
  Cases_on `oEL id nodes` >> simp[op_walk_def]
  >- (once_rewrite_tac[op_path_cases] >> simp[]) >>
  Cases_on `x` >> ONCE_REWRITE_TAC[op_path_cases] >>
  simp[EXISTS_PROD,op_prepend_def,OPTION_MAP_EQ_SOME,LET_THM] >>
  Cases_on `tr` >> simp[] >> metis_tac[]
QED

Theorem op_walk_total:
  !k id. op_shape n 0 nodes /\ id < LENGTH nodes /\ id < k ==>
    ?leaf rows trace. op_walk k nodes id w = SOME (leaf,trace) /\
      oEL leaf nodes = SOME (OPLeaf rows) /\ LENGTH trace <= id /\
      EVERY (λ(c,b). c < n) trace /\ op_agree trace w
Proof
  Induct >> simp[op_walk_def] >> rpt strip_tac >>
  `?node. oEL id nodes = SOME node` by metis_tac[oEL_EQ_EL] >>
  Cases_on `node` >> simp[LET_THM]
  >- (simp[op_agree_def] >> metis_tac[]) >>
  rename1 `oEL id nodes = SOME (OPAsk col no yes)` >>
  `col < n /\ no < id /\ yes < id` by metis_tac[op_shape_edge,ADD_CLAUSES] >>
  qabbrev_tac `child = if op_bit col w then yes else no` >>
  `child < id` by (rw[Abbr`child`]) >>
  first_x_assum (qspec_then `child` mp_tac) >>
  impl_tac >- (simp[] >> decide_tac) >>
  strip_tac >> simp[op_prepend_def,op_agree_def] >>
  fs[op_agree_def] >> metis_tac[LESS_EQ_LESS_TRANS,LESS_EQ]
QED

Theorem op_run_total:
  op_shape n 0 nodes /\ root < LENGTH nodes ==>
    ?leaf rows trace. op_run nodes root w = SOME (leaf,trace) /\
      oEL leaf nodes = SOME (OPLeaf rows) /\ LENGTH trace <= root /\
      EVERY (λ(c,b). c < n) trace /\ op_agree trace w
Proof simp[op_run_def] >> metis_tac[op_walk_total]
QED

Theorem op_path_replay:
  !nodes w id leaf trace. op_path nodes w id leaf trace ==>
    !v. op_agree trace v ==> op_path nodes v id leaf trace
Proof
  gen_tac >> gen_tac >> ho_match_mp_tac op_path_ind >>
  simp[op_agree_def] >> rpt strip_tac >> metis_tac[op_path_rules]
QED

Theorem op_run_frame:
  op_run nodes root w = SOME (leaf,tr) /\ op_agree tr v ==>
  op_run nodes root v = SOME (leaf,tr)
Proof simp[op_run_def,op_walk_path] >> metis_tac[op_path_replay]
QED

Theorem op_path_agrees:
  !nodes w id leaf tr. op_path nodes w id leaf tr ==> op_agree tr w
Proof
  gen_tac >> gen_tac >> ho_match_mp_tac op_path_ind >> simp[op_agree_def]
QED

(* This equivalence applies even when the world is outside a finite catalogue:
   the trace records exactly the answers needed to repeat this traversal. *)
Theorem op_run_frame_iff:
  op_run nodes root w = SOME (leaf,tr) ==>
  (op_run nodes root v = SOME (leaf,tr) <=> op_agree tr v)
Proof simp[op_run_def,op_walk_path] >> metis_tac[op_path_replay,op_path_agrees]
QED

(* A terminal ranking is canonical. Admission rows themselves are read
   extensionally, including repeated entries. *)
Definition op_increasing_def:
  (op_increasing ([]:num list) <=> T) /\
  (op_increasing [x] <=> T) /\
  (op_increasing (x::y::xs) <=> x < y /\ op_increasing (y::xs))
End

Definition op_leaf_ok_def:
  (op_leaf_ok ranks [] <=> T) /\
  (op_leaf_ok ranks (r::rs) <=>
    op_increasing ranks /\
    EVERY (λv. EVERY (MEM v) (r::rs)) ranks /\
    EVERY (λv. EVERY (MEM v) rs ==> MEM v ranks) r /\
    (ranks <> [] \/ EVERY (λrow. row = []) (r::rs)))
End

Theorem op_leaf_exact:
  rows <> [] ==>
  (op_leaf_ok ranks rows <=> op_increasing ranks /\
    (!v. MEM v ranks <=> EVERY (MEM v) rows) /\
    (ranks = [] ==> EVERY (λrow. row = []) rows))
Proof Cases_on `rows` >> simp[op_leaf_ok_def,EVERY_MEM] >> metis_tac[]
QED

(* Each sample retains the input mask and row until grouping is complete.
   Only the reached leaf and actual read count cross the worker boundary. *)
Definition op_collect_def:
  op_collect rows nodes root [] = SOME [] /\
  op_collect rows nodes root (w::ws) =
    case (oEL w rows, op_run nodes root w) of
      (SOME row,SOME (leaf,trace)) =>
         OPTION_MAP (λrest. (w,leaf,LENGTH trace,row)::rest)
           (op_collect rows nodes root ws)
    | _ => NONE
End

Definition op_rows_for_def:
  op_rows_for leaf samples =
    MAP (λ(w,l,d,row). row) (FILTER (λ(w,l,d,row). l = leaf) samples)
End

Definition op_groups_def:
  (op_groups i [] samples <=> T) /\
  (op_groups i (OPLeaf ranks::ns) samples <=>
    op_leaf_ok ranks (op_rows_for i samples) /\ op_groups (SUC i) ns samples) /\
  (op_groups i (OPAsk c no yes::ns) samples <=> op_groups (SUC i) ns samples)
End

Definition op_pairs_def:
  op_pairs samples = MAP (λ(w,l,d,row). (l,d)) samples
End

Definition op_report_partial_def:
  op_report_partial n rows present nodes root depth =
    if LENGTH rows = 2 ** n /\ op_increasing present /\
       op_shape n 0 nodes /\ root < LENGTH nodes /\
       (present <> [] \/ nodes = [OPLeaf []]) then
      case op_collect rows nodes root present of
        NONE => NONE
      | SOME samples =>
        let report = op_pairs samples in
        if op_groups 0 nodes samples /\ MAX_LIST (MAP SND report) = depth
        then SOME report else NONE
    else NONE
End

Definition op_report_def:
  op_report n rows nodes root depth =
    op_report_partial n rows (COUNT_LIST (LENGTH rows)) nodes root depth
End

Definition op_check_def:
  op_check n rows nodes root depth <=> IS_SOME (op_report n rows nodes root depth)
End

Theorem op_report_partial_exact:
  op_report_partial n rows present nodes root depth = SOME report <=>
    LENGTH rows = 2 ** n /\ op_increasing present /\ op_shape n 0 nodes /\
    root < LENGTH nodes /\ (present <> [] \/ nodes = [OPLeaf []]) /\
    ?samples. op_collect rows nodes root present = SOME samples /\
       op_groups 0 nodes samples /\ report = op_pairs samples /\
       MAX_LIST (MAP SND report) = depth
Proof simp[op_report_partial_def,LET_THM,AllCaseEqs()] >> metis_tac[]
QED

Theorem op_collect_masks:
  !ws samples. op_collect rows nodes root ws = SOME samples ==>
    MAP FST samples = ws
Proof
  Induct >> simp[op_collect_def,AllCaseEqs(),OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[]
QED

Theorem op_collect_mem:
  !ws samples. op_collect rows nodes root ws = SOME samples ==>
  !w l d row. MEM (w,l,d,row) samples <=>
    MEM w ws /\ oEL w rows = SOME row /\
    ?trace. op_run nodes root w = SOME (l,trace) /\ d = LENGTH trace
Proof
  Induct >> simp[op_collect_def,AllCaseEqs(),OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[] >> metis_tac[SOME_11,PAIR_EQ]
QED

Theorem op_rows_for_mem:
  MEM row (op_rows_for leaf samples) <=>
  ?w d. MEM (w,leaf,d,row) samples
Proof simp[op_rows_for_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem op_groups_sound:
  !ns i j ranks. op_groups i ns samples /\ oEL j ns = SOME (OPLeaf ranks) ==>
    op_leaf_ok ranks (op_rows_for (i+j) samples)
Proof
  Induct >> simp[oEL_def] >> Cases >> Cases_on `j` >> simp[oEL_def,op_groups_def,ADD_CLAUSES] >> metis_tac[ADD_CLAUSES]
QED

Theorem op_pairs_at:
  !samples i w l d row. oEL i samples = SOME (w,l,d,row) ==>
    oEL i (op_pairs samples) = SOME (l,d)
Proof simp[op_pairs_def,oEL_EQ_EL,EL_MAP,UNCURRY] >> metis_tac[FST,SND]
QED

Theorem op_collect_at:
  !ws samples i w. op_collect rows nodes root ws = SOME samples /\ oEL i ws = SOME w ==>
    ?l trace row. op_run nodes root w = SOME (l,trace) /\ oEL w rows = SOME row /\
         oEL i samples = SOME (w,l,LENGTH trace,row)
Proof
  Induct >> simp[op_collect_def,oEL_def,AllCaseEqs(),OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[oEL_def] >> metis_tac[]
QED

(* The semantic region of a leaf contains only rows of present worlds.
   A refusal row is a member of this region. An absent mask contributes
   no row. A shared leaf collects worlds from every path reaching it. *)
Definition op_leaf_row_def:
  op_leaf_row rows present nodes root l row <=>
    ?w trace. MEM w present /\ oEL w rows = SOME row /\
              op_run nodes root w = SOME (l,trace)
End

Theorem op_collected_leaf_rows:
  op_collect rows nodes root present = SOME samples ==>
  (MEM row (op_rows_for l samples) <=> op_leaf_row rows present nodes root l row)
Proof simp[op_rows_for_mem,op_leaf_row_def] >> metis_tac[op_collect_mem]
QED

Theorem op_report_leaf:
  op_report_partial n rows present nodes root depth = SOME report /\
  oEL leaf nodes = SOME (OPLeaf ranks) /\
  op_leaf_row rows present nodes root leaf visited ==>
  op_increasing ranks /\
  (!v. MEM v ranks <=> !row. op_leaf_row rows present nodes root leaf row ==> MEM v row) /\
  (ranks = [] ==> !row. op_leaf_row rows present nodes root leaf row ==> row = [])
Proof
  strip_tac >>
  qpat_x_assum `op_report_partial _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [op_report_partial_exact]) >>
  `op_leaf_ok ranks (op_rows_for leaf samples)` by
    (qpat_x_assum `op_groups _ _ _` mp_tac >>
     qpat_x_assum `oEL leaf _ = _` mp_tac >>
     metis_tac[op_groups_sound,ADD_CLAUSES]) >>
  `!row. MEM row (op_rows_for leaf samples) <=>
         op_leaf_row rows present nodes root leaf row`
    by (gen_tac >> irule op_collected_leaf_rows >> simp[]) >>
  `MEM visited (op_rows_for leaf samples)` by simp[] >>
  `op_rows_for leaf samples <> []` by (CCONTR_TAC >> fs[]) >>
  qpat_x_assum `op_leaf_ok _ _` mp_tac >> simp[op_leaf_exact,EVERY_MEM]
QED

Theorem op_collect_active:
  op_collect rows nodes root present = SOME samples /\ MEM w present ==>
  ?l trace row. oEL w rows = SOME row /\ op_run nodes root w = SOME (l,trace)
Proof
  strip_tac >> drule op_collect_masks >> strip_tac >>
  `?l d row. MEM (w,l,d,row) samples` by
     (qpat_x_assum `MEM w present` mp_tac >>
      first_x_assum (SUBST1_TAC o SYM) >> simp[MEM_MAP,EXISTS_PROD]) >>
  metis_tac[op_collect_mem]
QED

Theorem op_report_world:
  op_report_partial n rows present nodes root depth = SOME report /\ MEM w present ==>
  ?leaf ranks trace row.
    op_run nodes root w = SOME (leaf,trace) /\ oEL leaf nodes = SOME (OPLeaf ranks) /\
    oEL w rows = SOME row /\ op_agree trace w /\
    (ranks = [] ==> row = []) /\ EVERY (λr. MEM r row) ranks
Proof
  strip_tac >>
  `op_shape n 0 nodes /\ root < LENGTH nodes /\
    ?samples. op_collect rows nodes root present = SOME samples`
    by (fs[op_report_partial_exact] >> metis_tac[]) >>
  `?leaf ranks trace. op_run nodes root w = SOME (leaf,trace) /\
    oEL leaf nodes = SOME (OPLeaf ranks) /\ op_agree trace w`
    by (drule_all op_run_total >> disch_then (qspec_then `w` strip_assume_tac) >>
        metis_tac[]) >>
  `?row. oEL w rows = SOME row`
    by (drule_all op_collect_active >> strip_tac >> metis_tac[]) >>
  qexistsl_tac [`leaf`,`ranks`,`trace`,`row`] >> simp[] >>
  `op_leaf_row rows present nodes root leaf row` by
    (simp[op_leaf_row_def] >> qexistsl_tac [`w`,`trace`] >> simp[]) >>
  drule_all op_report_leaf >> disch_then strip_assume_tac >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem op_empty_report:
  op_report_partial n rows [] nodes root depth = SOME report <=>
    LENGTH rows = 2 ** n /\ nodes = [OPLeaf []] /\ root = 0 /\ depth = 0 /\ report = []
Proof
  simp[op_report_partial_exact,op_increasing_def,op_collect_def] >>
  eq_tac >> rw[] >> gvs[op_shape_def,op_pairs_def,op_groups_def,op_rows_for_def,op_leaf_ok_def]
QED

Theorem op_report_length:
  op_report_partial n rows present nodes root depth = SOME report ==>
  LENGTH report = LENGTH present
Proof
  simp[op_report_partial_exact] >> rpt strip_tac >>
  drule op_collect_masks >> simp[op_pairs_def] >> metis_tac[LENGTH_MAP]
QED

Theorem op_report_at:
  op_report_partial n rows present nodes root depth = SOME report /\
  oEL i present = SOME w ==>
  ?leaf trace. op_run nodes root w = SOME (leaf,trace) /\
    oEL i report = SOME (leaf,LENGTH trace) /\ LENGTH trace <= depth
Proof
  strip_tac >>
  qpat_x_assum `op_report_partial _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE[op_report_partial_exact]) >>
  drule_all op_collect_at >> strip_tac >>
  drule op_pairs_at >> strip_tac >> gvs[] >>
  irule_at (Pos last) MAX_LIST_PROPERTY >>
  simp[MEM_MAP,EXISTS_PROD] >> metis_tac[MEM_EL,oEL_EQ_EL]
QED

Theorem op_report_depth:
  op_report_partial n rows present nodes root depth = SOME report /\ present <> [] ==>
  ?i w leaf trace. oEL i present = SOME w /\ op_run nodes root w = SOME (leaf,trace) /\
    oEL i report = SOME (leaf,depth) /\ LENGTH trace = depth
Proof
  strip_tac >>
  `LENGTH report = LENGTH present` by metis_tac[op_report_length] >>
  `report <> []` by (Cases_on `present` >> Cases_on `report` >> fs[]) >>
  `depth = MAX_LIST (MAP SND report)` by fs[op_report_partial_exact] >>
  `MEM depth (MAP SND report)` by metis_tac[MAX_LIST_MEM,MAP_EQ_NIL] >>
  fs[MEM_MAP,EXISTS_PROD] >> rename1 `MEM (leaf,depth) report` >>
  `?i. oEL i report = SOME (leaf,depth)` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  `?w. oEL i present = SOME w` by metis_tac[oEL_EQ_EL] >>
  drule_all op_report_at >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem op_check_depth:
  op_check n rows nodes root depth ==>
  ?w leaf trace. w < LENGTH rows /\ op_run nodes root w = SOME (leaf,trace) /\
                 LENGTH trace = depth /\ depth <= root
Proof
  simp[op_check_def,IS_SOME_EXISTS,op_report_def] >> strip_tac >>
  `LENGTH rows = 2 ** n /\ op_shape n 0 nodes /\ root < LENGTH nodes`
    by fs[op_report_partial_exact] >>
  `COUNT_LIST (LENGTH rows) <> []` by
    (strip_tac >> qpat_x_assum `COUNT_LIST _ = []` (mp_tac o AP_TERM ``LENGTH:num list -> num``) >>
     simp[LENGTH_COUNT_LIST]) >>
  drule_all op_report_depth >> strip_tac >>
  `MEM w (COUNT_LIST (LENGTH rows))` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  fs[MEM_COUNT_LIST] >> metis_tac[op_run_total,SOME_11,PAIR_EQ]
QED

Theorem op_check_world:
  op_check n rows nodes root depth /\ w < LENGTH rows ==>
  ?leaf ranks trace. op_run nodes root w = SOME (leaf,trace) /\
    oEL leaf nodes = SOME (OPLeaf ranks) /\ LENGTH trace <= depth /\
    op_agree trace w /\ (ranks = [] ==> EL w rows = []) /\
    EVERY (λr. MEM r (EL w rows)) ranks
Proof
  simp[op_check_def,IS_SOME_EXISTS,op_report_def] >> strip_tac >>
  `oEL w (COUNT_LIST (LENGTH rows)) = SOME w`
     by simp[oEL_EQ_EL,COUNT_LIST_GENLIST,EL_GENLIST] >>
  `MEM w (COUNT_LIST (LENGTH rows))` by simp[MEM_COUNT_LIST] >>
  drule_all op_report_at >> strip_tac >>
  drule_all op_report_world >> strip_tac >> gvs[oEL_EQ_EL] >> metis_tac[]
QED
