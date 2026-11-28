Theory observationPlanWarrant
Ancestors observationPlanCheck commonWitness list rich_list option pair

(* A rule occurrence has a published Candle case label. Multiple occurrences
   may share a name or a predicate. Each is retained in the claim inventory. *)
Definition opw_admitted_def:
  opw_admitted rules candidates holds world =
    FILTER (λrank. EVERY (λrule. holds (SND rule) world rank) rules) candidates
End

Definition opw_cases_def:
  opw_cases rules candidates holds worlds =
    MAP (λrule. (FST rule, FILTER (λrank. EVERY (λw. holds (SND rule) w rank) worlds) candidates)) rules
End

Theorem opw_admitted_mem:
  MEM rank (opw_admitted rules candidates holds w) <=>
  MEM rank candidates /\ !rule. MEM rule rules ==> holds (SND rule) w rank
Proof simp[opw_admitted_def,MEM_FILTER,EVERY_MEM] >> metis_tac[]
QED

Triviality opw_has_member:
  xs <> [] <=> ?x. MEM x xs
Proof Cases_on `xs` >> simp[] >> metis_tac[]
QED

Theorem opw_common:
  rules <> [] /\ worlds <> [] ==>
  (common_value (opw_cases rules candidates holds worlds) rank <=>
   !w. MEM w worlds ==> MEM rank (opw_admitted rules candidates holds w))
Proof
  PURE_REWRITE_TAC[common_value_def,opw_cases_def,EVERY_MAP,combinTheory.o_DEF] >>
  simp[EVERY_MEM,MEM_FILTER,opw_admitted_mem,opw_has_member] >> metis_tac[]
QED

Definition opw_worlds_def:
  opw_worlds nodes root leaf present =
    FILTER (λw. case op_run nodes root w of NONE => F | SOME (l,tr) => l = leaf) present
End

Theorem opw_worlds_mem:
  MEM w (opw_worlds nodes root leaf present) <=>
  MEM w present /\ ?tr. op_run nodes root w = SOME (leaf,tr)
Proof
  simp[opw_worlds_def,MEM_FILTER] >> Cases_on `op_run nodes root w` >> simp[] >>
  Cases_on `x` >> simp[] >> metis_tac[]
QED

Theorem opw_leaf_rows:
  (!w. MEM w present ==> oEL w rows = SOME (opw_admitted rules candidates holds w)) ==>
  (op_leaf_row rows present nodes root leaf row <=>
   ?w. MEM w (opw_worlds nodes root leaf present) /\ row = opw_admitted rules candidates holds w)
Proof simp[op_leaf_row_def,opw_worlds_mem] >> metis_tac[SOME_11]
QED

(* All paths entering a hash-consed terminal contribute to one common claim.
   The native certificate checks the rows for every physically admitted world.
   The donor must separately prove membership at the current stamped scope. *)
Theorem opw_accepted_warrant:
  op_report_partial n rows present nodes root depth = SOME report /\
  oEL leaf nodes = SOME (OPLeaf ranks) /\ rules <> [] /\
  opw_worlds nodes root leaf present <> [] /\
  (!w. MEM w present ==> oEL w rows = SOME (opw_admitted rules candidates holds w)) ==>
  (common_decision current certified
     (opw_cases rules candidates holds (opw_worlds nodes root leaf present)) rank = 0 <=>
    current = certified /\ MEM rank ranks)
Proof
  strip_tac >>
  qpat_assum `opw_worlds _ _ _ _ <> []` (qx_choose_then `w` assume_tac o REWRITE_RULE [opw_has_member]) >>
  `!row. op_leaf_row rows present nodes root leaf row <=>
         ?w. MEM w (opw_worlds nodes root leaf present) /\ row = opw_admitted rules candidates holds w`
    by (gen_tac >> irule opw_leaf_rows >> simp[]) >>
  `op_leaf_row rows present nodes root leaf (opw_admitted rules candidates holds w)`
    by (qpat_x_assum `!row. op_leaf_row _ _ _ _ _ row <=> _` (fn th => PURE_REWRITE_TAC[th]) >> qexists_tac `w` >> simp[]) >>
  drule_all op_report_leaf >> strip_tac >>
  `opw_cases rules candidates holds (opw_worlds nodes root leaf present) <> []` by simp[opw_cases_def] >>
  `common_value (opw_cases rules candidates holds (opw_worlds nodes root leaf present)) rank <=> MEM rank ranks`
    by (qpat_x_assum `!v. MEM v ranks <=> _` (qspec_then `rank` (fn th => PURE_ONCE_REWRITE_TAC[th])) >>
        asm_simp_tac (srw_ss()) [opw_common] >> metis_tac[]) >>
  rw[common_decision_def] >> fs[]
QED

(* Looking only at the first route to a shared terminal licenses rank 1
   incorrectly, even though rank 0 remains admissible on every route. *)
Theorem opw_single_path_overstates_shared_warrant:
  let labels = [(9n,0n)]; ranks = [0n;1n]; admit = (λg w r:num. r = 0 \/ w = 0) in
    common_decision cut cut (opw_cases labels ranks admit [0]) 1 = 0 /\
    common_decision cut cut (opw_cases labels ranks admit [0;1]) 1 = 3 /\
    common_decision cut cut (opw_cases labels ranks admit [0;1]) 0 = 0
Proof simp[LET_THM,opw_cases_def,common_decision_def,common_value_def]
QED
