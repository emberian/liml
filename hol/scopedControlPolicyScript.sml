Theory scopedControlPolicy
Ancestors scopedControlMenu scopedObserverPolicy scopedInteractionGate scopedReplyFamily
          scopedOperationProgram residentSource residentExpr pair list option numpair arithmetic sorting relation

Definition scp_version_def:
  scp_version (SFEdition carrier version cases) = version
End
Definition scp_case_count_def:
  scp_case_count (SFEdition carrier version cases) = LENGTH cases
End

(* Ground coordinates are present only for requests. For an edition choice the
   target coordinates describe all declared cases, including dormant ones. *)
Definition scp_fields_def:
  scp_fields ed (SIGAsk site (r,q,w)) = (0n,site,r,q,w,ed) /\
  scp_fields ed (SIGGrow name target) = (1n,name,0n,0n,0n,target) /\
  scp_fields ed SIGStep = (2n,0n,0n,0n,0n,ed)
End

(* The runtime lays out the fifteen Nat bindings in lexical name order.
   The original menu ordinal survives filtering. *)
Definition scp_coords_def:
  scp_coords ed slots missing catalog row (i,edit:sig_choice,effect) =
    let (kind,name,r,q,w,target) = scp_fields ed effect in
      [LENGTH slots;EL 6 row;scp_case_count ed;LENGTH catalog;scp_version ed;i;kind;
       LENGTH (nub missing);name;q;EL 7 row;r;scp_case_count target;scp_version target;w]
End

Definition scp_score_def:
  scp_score eval policy ed slots missing catalog row journal entry =
    OPTION_MAP (\(eligible,priority). if eligible then SOME (priority,entry) else NONE)
      (sop_grade eval policy (scp_coords ed slots missing catalog row entry) (row::journal))
End
Definition scp_candidates_def:
  scp_candidates eval policy ed slots missing catalog row journal =
    sop_collect (scp_score eval policy ed slots missing catalog row journal)
      (scm_menu ed (SFWait slots missing) catalog)
End

Triviality scp_accept_grade:
  OPTION_MAP (\(eligible,p). if eligible then SOME (p,incoming) else NONE) g =
      SOME (SOME (priority,entry)) <=> incoming = entry /\ g = SOME (T,priority)
Proof
  Cases_on `g` >> simp[] >> Cases_on `x` >> Cases_on `q` >> simp[] >> metis_tac[]
QED

Theorem scp_candidates_exact:
  scp_candidates eval policy ed slots missing catalog row journal = SOME accepted ==>
  (MEM (priority,i,edit,effect) accepted <=>
   MEM (i,edit,effect) (scm_menu ed (SFWait slots missing) catalog) /\
   so_run_with eval (scp_coords ed slots missing catalog row (i,edit,effect)) (row::journal) []
     policy = SOValue (SOPair SOBool SONat) (npair 1 priority))
Proof
  simp[scp_candidates_def] >> strip_tac >> imp_res_tac sop_collect_member >>
  asm_rewrite_tac[] >> simp[scp_score_def,scp_accept_grade,sop_grade_exact]
QED

Theorem scp_candidates_defined:
  IS_SOME (scp_candidates eval policy ed slots missing catalog row journal) <=>
  EVERY (\entry. IS_SOME (sop_grade eval policy
       (scp_coords ed slots missing catalog row entry) (row::journal)))
    (scm_menu ed (SFWait slots missing) catalog)
Proof simp[scp_candidates_def,sop_collect_defined,scp_score_def,IS_SOME_MAP]
QED

Theorem scp_candidates_cong:
  (!cells. sop_grade a policy cells (row::journal) = sop_grade b policy cells (row::journal)) ==>
  scp_candidates a policy ed slots missing catalog row journal =
  scp_candidates b policy ed slots missing catalog row journal
Proof
  strip_tac >>
  `scp_score a policy ed slots missing catalog row journal =
   scp_score b policy ed slots missing catalog row journal` by simp[FUN_EQ_THM,scp_score_def] >>
  simp[scp_candidates_def]
QED

Triviality scp_collect_order:
  !entries scored. SORTED $< (MAP item entries) /\ sop_collect f entries = SOME scored /\
    (!a b. f a = SOME (SOME b) ==> key b = item a) ==> SORTED $< (MAP key scored)
Proof
  Induct >> simp[sop_collect_def,less_sorted_eq] >> rpt gen_tac >>
  Cases_on `f h` >> Cases_on `sop_collect f entries` >> simp[] >>
  Cases_on `x` >> simp[less_sorted_eq] >> rw[] >> gvs[MEM_MAP] >> metis_tac[sop_collect_member]
QED

Theorem scp_candidates_order:
  scp_candidates eval policy ed slots missing catalog row journal = SOME scored ==>
  SORTED $< (MAP (FST o SND) scored)
Proof
  rw[scp_candidates_def] >>
  `!a b. scp_score eval policy ed slots missing catalog row journal a = SOME (SOME b) ==>
         (FST o SND) b = FST a` by simp[FORALL_PROD,scp_score_def,scp_accept_grade] >>
  metis_tac[scp_collect_order,scm_menu_order]
QED

Theorem scp_candidates_ordinals:
  scp_candidates eval policy ed slots missing catalog row journal = SOME scored ==>
  ALL_DISTINCT (MAP (FST o SND) scored)
Proof
  strip_tac >> irule SORTED_ALL_DISTINCT >> qexists_tac `$<` >>
  simp[transitive_LESS,irreflexive_def] >> metis_tac[scp_candidates_order]
QED

(* These two programs use only the lexically ordered Nat parameters.
   Every choice gets a total Bool/Nat score, including ineligible choices. *)
Definition scp_paid_policy_def:
  scp_paid_policy =
    SOReturn (SOPair SOBool SONat) (SOExpr 0
      [SOIf (SOEq (SOCell 6) (SOLit 2)) (SOEq (SOCell 7) (SOLit 0)) (SOLit 0);
       SOLit 0])
End

Definition scp_named_policy_def:
  scp_named_policy wanted =
    SOReturn (SOPair SOBool SONat) (SOExpr 0
      [SOIf (SOEq (SOCell 6) (SOLit 1)) (SOEq (SOCell 8) (SOLit wanted)) (SOLit 0);
       SOLit 0])
End

Theorem scp_rules_on_cells:
  let cells = [active;arg;caseN;catalogN;edition;index;kind;missingN;name;
               question;answer;root;targetN;targetEdition;witness] in
    sop_grade so_terms scp_paid_policy cells rows = SOME (kind = 2 /\ missingN = 0,0) /\
    sop_grade so_terms (scp_named_policy wanted) cells rows = SOME (kind = 1 /\ name = wanted,0)
Proof
  simp[LET_THM,sop_grade_exact,scp_paid_policy_def,scp_named_policy_def,
       so_run_with_def,so_read_def,so_terms_def,so_lower_def,so_env_def,
       so_cell_def,residentSourceTheory.interpret_def,residentExprTheory.read_field_def,
       residentExprTheory.safe_index_def,so_one_def,so_take_def] >>
  rw[] >> simp[]
QED
Theorem scp_control_rules:
  sop_grade so_terms scp_paid_policy
    (scp_coords ed slots missing cat row (i,edit,effect)) rows =
      SOME (effect = SIGStep /\ missing = [],0) /\
  sop_grade so_terms (scp_named_policy wanted)
    (scp_coords ed slots missing cat row (i,edit,effect)) rows =
      SOME ((?target. effect = SIGGrow wanted target),0)
Proof
  Cases_on `effect` >>
  simp[scp_coords_def,scp_fields_def,LET_THM,
       SIMP_RULE (srw_ss()) [LET_THM] scp_rules_on_cells] >>
  rename1 `SIGAsk site g` >> PairCases_on `g` >>
  simp[scp_fields_def,LET_THM,SIMP_RULE (srw_ss()) [LET_THM] scp_rules_on_cells]
QED

Theorem scp_rules_total:
  IS_SOME (scp_candidates so_terms scp_paid_policy ed slots missing catalog row journal) /\
  IS_SOME (scp_candidates so_terms (scp_named_policy wanted) ed slots missing catalog row journal)
Proof simp[scp_candidates_defined,EVERY_MEM,FORALL_PROD,scp_control_rules]
QED

Triviality scp_true_grade:
  (so_run_with eval cells rows [] policy = SOValue (SOPair SOBool SONat) (npair 1 p)) <=>
  sop_grade eval policy cells rows = SOME (T,p)
Proof simp[sop_grade_exact]
QED

Triviality scp_step_selection:
  sig_select ed seen cat edit = SOME SIGStep ==> edit = SIGResume
Proof Cases_on `edit` >> simp[sig_select_ask,sig_select_adopt]
QED

Triviality scp_grow_selection:
  sig_select ed seen cat edit = SOME (SIGGrow name target) ==> edit = SIGAdopt name
Proof Cases_on `edit` >> simp[sig_select_ask,sig_select_adopt,sig_select_resume] >> metis_tac[]
QED

Theorem scp_paid_picks:
  scp_candidates so_terms scp_paid_policy ed slots missing catalog row journal = SOME accepted ==>
  (MEM (p,i,edit,effect) accepted <=>
   p = 0 /\ i = LENGTH slots + LENGTH catalog /\ missing = [] /\ edit = SIGResume /\ effect = SIGStep)
Proof
  strip_tac >> drule scp_candidates_exact >> simp[scp_true_grade,scp_control_rules] >>
  metis_tac[scm_menu_member,scm_resume,scp_step_selection]
QED

Theorem scp_named_picks:
  ALL_DISTINCT (MAP FST catalog) /\
  scp_candidates so_terms (scp_named_policy name) ed slots missing catalog row journal = SOME accepted ==>
  (MEM (p,i,edit,effect) accepted <=>
   ?j target. j < LENGTH catalog /\ p = 0 /\ i = LENGTH slots + j /\
              EL j catalog = (name,target) /\ sf_extends ed target /\
              edit = SIGAdopt name /\ effect = SIGGrow name target)
Proof
  strip_tac >> drule_then (fn th => PURE_REWRITE_TAC[th]) scp_candidates_exact >>
  simp[scp_true_grade,scp_control_rules] >> eq_tac >> rw[]
  >- (`edit = SIGAdopt name` by metis_tac[scm_menu_member,scp_grow_selection] >>
      gvs[scm_adopt] >> metis_tac[]) >>
  gvs[scm_adopt] >> metis_tac[]
QED
