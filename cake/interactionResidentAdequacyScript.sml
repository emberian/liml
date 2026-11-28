Theory interactionResidentAdequacy
Ancestors
  interactionResidentTranslation interactionResidentReplayWire interactionResidentCodec
  interactionResidentParts interactionResidentWords interactionResidentReplay
  interactionResidentLaws interactionResidentMount interactionResident ml_translator list

(* An actual native reply also determines the abstract data it represents. *)
Triviality ira_shared_result:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Triviality ira_decode_unique:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

val ira_represent = MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)
  |> REWRITE_RULE [IsTypeRep_def];

Theorem ira_worker_exact:
  AppReturns (LIST_TYPE NUM ws) rrx_wire_v (LIST_TYPE NUM out) <=> rrx_wire ws = out
Proof
  reverse eq_tac >- (strip_tac >> gvs[rrx_wire_returns]) >> strip_tac >>
  `?u. LIST_TYPE NUM out u /\ LIST_TYPE NUM (rrx_wire ws) u`
    by metis_tac[ira_shared_result,ira_represent,rrx_wire_returns] >>
  metis_tac[ira_decode_unique]
QED

Definition ira_call_def:
  ira_call ws out <=> AppReturns (LIST_TYPE NUM ws) rrx_wire_v (LIST_TYPE NUM out)
End

Theorem ira_call_exact:
  ira_call ws out <=> rrx_wire ws = out
Proof simp[ira_call_def,ira_worker_exact]
QED

val ira_code_and_stack = MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_stack_exact);
val ira_code_and_message = MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_msg_exact);

Theorem ira_load:
  ira_call (1::pc::(iwr_code c ++ iwr_stack wires)) out <=>
  rrc_load pc (c,wires) = out
Proof
  `iwr_code c ++ iwr_stack wires = iwr_pair iwr_code iwr_stack (c,wires)`
    by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[ira_call_exact,rrx_wire_def,rrc_wire_def,MATCH_MP rrc_whole_round ira_code_and_stack]
QED

Theorem ira_show:
  ira_call (2::pc::iwr_code code) out <=> rrc_show pc code = out
Proof
  simp[ira_call_exact,rrx_wire_def,rrc_wire_def,MATCH_MP rrc_whole_round ird_code_exact]
QED

Theorem ira_step:
  ira_call (3::pc::(iwr_code code ++ iwr_msg msg)) out <=> rrc_step pc (code,msg) = out
Proof
  `iwr_code code ++ iwr_msg msg = iwr_pair iwr_code iwr_msg (code,msg)` by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[ira_call_exact,rrx_wire_def,rrc_wire_def,MATCH_MP rrc_whole_round ira_code_and_message]
QED

(* The independently interpreted source controls can have any type. *)
Definition ira_receipt_def:
  ira_receipt get send pack s msg =
    case send s msg of NONE => [] | SOME t =>
      case get t of NONE => [] | SOME port => 1 :: pack t :: iwr_port port
End

Theorem ira_step_source:
  rr_valid code /\ irm_implements get send good pack code /\ good s ==>
  (ira_call (3::pack s::(iwr_code code ++ iwr_msg msg)) out <=>
    ira_receipt get send pack s msg = out)
Proof
  rw[ira_step,rrc_step_def,ira_receipt_def,irm_implements_def] >>
  Cases_on `send s msg` >> gvs[] >>
  `good x` by metis_tac[] >> simp[]
QED

Theorem ira_reopen:
  ira_call (5::pc::(iwr_code code ++ iwr_list iwr_msg tape)) (rrx_result result) <=>
    rrt_replay code pc tape = result
Proof simp[ira_call_exact,rrx_replay_round,rrx_result_injective]
QED

Theorem ira_audit:
  ira_call (6::pc::(iwr_code code ++
    (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape))) (rrx_result result) <=>
    rrt_audit code pc allowed tape = result
Proof pure_rewrite_tac[ira_call_exact,rrx_audit_round,rrx_result_injective] >> simp[]
QED
