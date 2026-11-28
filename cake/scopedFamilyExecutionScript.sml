Theory scopedFamilyExecution
Ancestors scopedFamilyTelescope scopedReplyFamily scopedOperationProgram residentSubscription scopedOperationExecution requestMoveExecution
          vatWire vatTranslation residentChecker residentCalculus calculusWire
          residentSource ml_translator list option pair arithmetic

(* Each selected ground is checked against the facts at this receiving cut. *)
Definition sfe_ground_def:
  sfe_ground fs (r,q,w) <=>
    AppReturns (LIST_TYPE NUM (17::rc_check_packet fs [] (RKnown r q w)
                      (RGround (RLit r) (RLit q)))) vat_wire_v (LIST_TYPE NUM [1])
End

Theorem sfe_ground_exact:
  !ground. sfe_ground fs ground <=> MEM ground fs
Proof
  gen_tac >> PairCases_on `ground` >>
  simp[sfe_ground_def,worker_returns_exact,wire_contextual_check,rc_answer_def,
       rc_decide_def,rc_context_check_def,rc_type_check_def,rc_infer_def,rc_admits_def] >>
  rw[]
QED

(* Instantiate the authored callback at its actual context, extension and
   result type. The worker performs typechecking before reducing the body. *)
Definition sfe_callback_def:
  sfe_callback fs G args body A B v <=>
    AppReturns (LIST_TYPE NUM (20::rc_inst_packet fs [] G args body A B))
               vat_wire_v (LIST_TYPE NUM [1;v])
End

Theorem sfe_callback_exact:
  sfe_callback fs G args body A B v <=>
  rc_inst_check fs [] G args body A B /\
  rc_eval (K 0) (rc_sub (rc_list_sub args) body) = v
Proof simp[sfe_callback_def,worker_returns_exact,wire_contextual_run,rc_run_inst_exact]
QED

(* Execute the same scalar tape as the resident evaluator. A malformed row
   bank is excluded by admission before the native schedule can be used. *)
Definition sfe_eval_def:
  sfe_eval bank e =
    case vat_wire (8::LENGTH bank::(FLAT bank ++ compile_source (sf_lower e))) of
      [1;n] => SOME n | _ => NONE
End

Theorem sfe_eval_exact:
  EVERY (\r. LENGTH r = 8) bank ==> sfe_eval bank = sf_eval bank
Proof
  rw[FUN_EQ_THM,sfe_eval_def,sf_eval_def,residentExecutionTheory.resident_wire_source] >>
  BasicProvers.every_case_tac >> fs[]
QED

Theorem sfe_scalar_returns:
  EVERY (\r. LENGTH r = 8) bank ==>
  (rs_operand bank (sf_lower e) n <=> sfe_eval bank e = SOME n)
Proof simp[sfe_eval_exact,rs_operand_exact,sf_eval_def]
QED

(* The host checks each distinct triple once in the order of its first slot.
   Repeated slots remain visible in both a pending schedule and a paid one. *)
Definition sfe_missing_def:
  sfe_missing fs slots = FILTER (\t. ~sfe_ground fs t) (sf_holes [] slots)
End

Triviality sfe_filter_nub:
  !xs. FILTER P (nub xs) = nub (FILTER P xs)
Proof Induct >> simp[nub_def] >> rw[] >> simp[nub_def,MEM_FILTER] >> metis_tac[]
QED

Theorem sfe_missing_exact:
  sfe_missing fs slots = sf_holes fs slots
Proof simp[sfe_missing_def,sf_holes_def,FILTER_REVERSE,sfe_filter_nub,sfe_ground_exact]
QED

Triviality sfe_admit_shape:
  rs_admit q row <=> LENGTH q = 7 /\ row = q ++ [LAST row]
Proof
  simp[rs_admit_exact] >> eq_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

Definition sfe_report_def:
  sfe_report fs (SFEdition ty ver cs) q row journal =
    if ~sf_wf (SFEdition ty ver cs) \/ ~rs_admit q row \/
       ~so_value ty (LAST row) \/ ~EVERY (\r. LENGTH r = 8) journal then SFUnavailable
    else case sf_require_with (sfe_eval (row::journal)) cs of
      NONE => SFUnavailable
    | SOME slots => let missing = sfe_missing fs slots in
                    if missing = [] then SFPaid slots else SFWait slots missing
End

Theorem sfe_report_exact:
  sfe_report fs edition q row journal = sf_gate fs edition q row journal
Proof
  Cases_on `edition` >> Cases_on `EVERY (\r:num list. LENGTH r = 8) journal` >>
  Cases_on `LENGTH (q:num list) = 7` >> Cases_on `row = q ++ [LAST row]` >>
  fs[sfe_report_def,sf_gate_def,sfe_admit_shape,sfe_missing_exact,sf_require_def] >>
  `LENGTH row = 8` by
    (qpat_x_assum `row = q ++ [_]` (mp_tac o AP_TERM ``LENGTH : num list -> num``) >> simp[]) >>
  simp[sfe_eval_exact]
QED

Theorem sfe_accept_exact:
  sfe_report fs (SFEdition ty ver cs) q row journal = SFPaid slots <=>
  sf_wf (SFEdition ty ver cs) /\ LENGTH q = 7 /\ row = q ++ [LAST row] /\
  so_value ty (LAST row) /\ EVERY (\r. LENGTH r = 8) journal /\
  sf_require (row::journal) cs = SOME slots /\
  (!ground. MEM ground (MAP SND slots) ==> MEM ground fs)
Proof simp[sfe_report_exact,sf_gate_paid_iff]
QED

(* A callback gets a Ground binder at each selected occurrence. An authored
   term can inspect a different slot when the active telescope changes. *)
Definition sfe_consume_def:
  sfe_consume fs q row journal edition slots body A B v <=>
    sfe_report fs edition q row journal = SFPaid slots /\
    let grounds = MAP SND slots in
      sfe_callback grounds (sft_types slots) (sft_values slots) body A B v
End

Theorem sfe_consume_exact:
  sfe_consume fs q row journal (SFEdition ty ver cs) slots body A B v <=>
  let grounds = MAP SND slots; args = sft_values slots in
    sf_wf (SFEdition ty ver cs) /\ LENGTH q = 7 /\ row = q ++ [LAST row] /\
    so_value ty (LAST row) /\
    EVERY (\r. LENGTH r = 8) journal /\ sf_require (row::journal) cs = SOME slots /\
    (!g. MEM g grounds ==> MEM g fs) /\
    rc_inst_check grounds [] (sft_types slots) args body A B /\
    rc_eval (K 0) (rc_sub (rc_list_sub args) body) = v
Proof simp[sfe_consume_def,sfe_accept_exact,sfe_callback_exact,LET_THM,CONJ_ASSOC]
QED

Theorem sfe_consume_ground:
  sfe_consume fs q row journal edition slots body A (RGround (RLit r) (RLit k)) w ==>
  MEM (r,k,w) (MAP SND slots) /\ MEM (r,k,w) fs
Proof
  Cases_on `edition` >>
  simp[sfe_consume_def,sfe_callback_def,sfe_accept_exact,worker_returns_exact,wire_contextual_run,LET_THM] >>
  rpt strip_tac >> imp_res_tac rc_run_ground_receipt >> fs[]
QED

(* Both cases ask at the same address. The second slot exists precisely for
   answer 7, and returns an earlier journal reading through its own binder. *)
Definition sfe_example_def:
  sfe_example = SFEdition SONat 1 [
    SFCase 3 (SFBool T) (SFLit 4) SFArg SFResult;
    SFCase 8 (SFEq SFResult (SFLit 7)) (SFLit 4) SFArg (SFJournal 0 7)]
End

Theorem sfe_inhomogeneous_callback:
  let q = [1;2;3;4;5;6;8]; earlier = [[2;2;4;1;8;5;0;21]];
      slots = [(3,4,8,7);(8,4,8,21)]; ty = RGround (RLit 4) (RLit 8)
  in
    sfe_consume [(4,8,7);(4,8,21)] q (q ++ [7]) earlier sfe_example slots (RVar 1) ty ty 21 /\
    sfe_report [(4,8,7)] sfe_example q (q ++ [7]) earlier = SFWait slots [(4,8,21)] /\
    sfe_report [(4,8,6)] sfe_example q (q ++ [6]) [] = SFPaid [(3,4,8,6)] /\
    ~sfe_consume [(4,8,6)] q (q ++ [6]) [] sfe_example [(3,4,8,6)] (RVar 1) ty ty 21
Proof simp[LET_THM,sfe_example_def,sfe_consume_exact,sfe_report_exact] >> EVAL_TAC
QED
