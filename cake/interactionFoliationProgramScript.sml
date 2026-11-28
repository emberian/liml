Theory interactionFoliationProgram
Ancestors interactionFoliationDecision interactionFoliationProbe scopedOperationExecution
          scopedOperationProgram residentSubscription residentSource residentExpr numpair
          list option pair alist arithmetic

(* Seven ordinary lexical cells in canonical name order. A fresh name has
   no old grade and starts unarmed. The owner supplies its input/display
   lens independently from the proposed clock program. *)
Definition ifx_args_def:
  ifx_args old live inputs visible (a:num) =
    [if MEM a live then 1 else 0; LENGTH live; option_CASE (ALOOKUP old a) 0 I;
     if IS_SOME (ALOOKUP old a) then 1 else 0; a;
     if MEM a inputs then 1 else 0; if MEM a visible then 1 else 0]
End

Definition ifx_answer_def:
  ifx_answer p args b u <=>
    so_run args [] [] p = SOValue (SOPair SOBool SONat) (npair (if b then 1 else 0) u)
End

Definition ifx_eval_def:
  ifx_eval p args =
    case so_run_with soe_terms args [] [] p of
      SOValue t packed =>
        if t = SOPair SOBool SONat /\ (nfst packed = 0 \/ nfst packed = 1)
        then SOME (nfst packed = 1, nsnd packed) else NONE
    | _ => NONE
End

Theorem ifx_eval_exact:
  ifx_eval p args = SOME (b,u) <=> ifx_answer p args b u
Proof
  Cases_on `b` >> simp[ifx_eval_def,ifx_answer_def,soe_program_exact] >>
  Cases_on `so_run args [] [] p` >> simp[] >>
  Q.SPEC_THEN `n` STRUCT_CASES_TAC npair_cases >> simp[] >> metis_tac[DECIDE ``0n <> 1``]
QED

Theorem ifx_pair_packets:
  ifx_answer (SOReturn (SOPair SOBool SONat) (SOExpr 0 terms))
    (ifx_args old live inputs visible a) b u <=>
  LIST_REL (rs_operand (so_env (ifx_args old live inputs visible a) []))
    (MAP (so_lower 7) terms) [if b then 1 else 0;u]
Proof
  qabbrev_tac `cells = ifx_args old live inputs visible a` >>
  `LENGTH cells = 7` by simp[Abbr`cells`,ifx_args_def] >>
  mp_tac (Q.INST [`cells` |-> `cells`, `rows` |-> `[]`, `need` |-> `0`,
      `A` |-> `SOPair SOBool SONat`, `ts` |-> `terms`,
      `arg` |-> `npair (if b then 1 else 0) u`] soe_typed_argument) >>
  Cases_on `b` >>
  simp[ifx_answer_def,GSYM soe_program_exact,so_run_with_def,AllCaseEqs(),
       Abbr`cells`,ifx_args_def,so_value_def,so_leaves_def]
QED

Definition ifx_rows_def:
  (ifx_rows p args [] = SOME []) /\
  (ifx_rows p args (a::rest) =
    OPTION_BIND (ifx_eval p (args a)) (λanswer.
      OPTION_MAP (CONS (a,answer)) (ifx_rows p args rest)))
End

Theorem ifx_rows_exact:
  !names rows. ifx_rows p args names = SOME rows <=>
    LIST_REL (λa (name,b,u). name = a /\ ifx_answer p (args a) b u) names rows
Proof
  Induct >- (Cases_on `rows` >> simp[ifx_rows_def]) >>
  gen_tac >> Cases_on `rows`
  >- (pop_assum kall_tac >> Cases_on `ifx_eval p (args h)` >>
      Cases_on `ifx_rows p args names` >> simp[ifx_rows_def]) >>
  PairCases_on `h'` >>
  first_x_assum (qspec_then `t` assume_tac) >>
  Cases_on `ifx_eval p (args h)` >> Cases_on `ifx_rows p args names` >>
  gvs[ifx_rows_def,GSYM ifx_eval_exact] >> metis_tac[]
QED

Definition ifx_armed_def:
  ifx_armed rows a = FST (option_CASE (ALOOKUP rows a) (F,0n) I)
End
Definition ifx_grade_def:
  ifx_grade rows a = SND (option_CASE (ALOOKUP rows a) (F,0n) I)
End

Datatype: ifx_result = IFXFault | IFXLanding ((num # bool # num) list) | IFXConflict (num list) num
End

Definition ifx_judge_def:
  ifx_judge p names old live inputs visible =
    case ifx_rows p (ifx_args old live inputs visible) names of NONE => IFXFault
    | SOME rows =>
      case ifd_first (λa. option_CASE (ALOOKUP old a) 0 I) (λa. MEM a live)
                     (ifx_grade rows) (ifx_armed rows) inputs visible of
        NONE => IFXLanding rows | SOME (word,v) => IFXConflict word v
End

Theorem ifx_landing_exact:
  ifx_judge p names old live inputs visible = IFXLanding rows <=>
    LIST_REL (λa (name,b,u). name = a /\
      ifx_answer p (ifx_args old live inputs visible a) b u) names rows /\
    ifp_agree (λa. MEM a inputs) (λv. MEM v visible)
       (λa. option_CASE (ALOOKUP old a) 0 I) (λa. MEM a live) (ifx_grade rows) (ifx_armed rows)
Proof
  PURE_REWRITE_TAC[GSYM ifx_rows_exact,GSYM ifd_exact,ifx_judge_def] >>
  Cases_on `ifx_rows p (ifx_args old live inputs visible) names` >> simp[] >>
  Cases_on `x = rows` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem ifx_conflict_exact:
  ifx_judge p names old live inputs visible = IFXConflict word v <=>
    ?rows. ifx_rows p (ifx_args old live inputs visible) names = SOME rows /\
      ifd_first (λa. option_CASE (ALOOKUP old a) 0 I) (λa. MEM a live)
                (ifx_grade rows) (ifx_armed rows) inputs visible = SOME (word,v)
Proof
  simp[ifx_judge_def] >>
  Cases_on `ifx_rows p (ifx_args old live inputs visible) names` >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem ifx_conflict_visible:
  ifx_judge p names old live inputs visible = IFXConflict word v ==>
    ?rows. LIST_REL (λa (name,b,u). name = a /\
             ifx_answer p (ifx_args old live inputs visible a) b u) names rows /\
      LENGTH word <= 1 /\ EVERY (λa. MEM a inputs) word /\ MEM v visible /\
      ifp_run (λa. option_CASE (ALOOKUP old a) 0 I) (λa. MEM a live) word v <>
      ifp_run (ifx_grade rows) (ifx_armed rows) word v
Proof
  PURE_REWRITE_TAC[ifx_conflict_exact,GSYM ifx_rows_exact] >>
  strip_tac >> qexists_tac `rows` >> simp[] >>
  drule ifd_witness >> simp[]
QED
