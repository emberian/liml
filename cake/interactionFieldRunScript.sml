Theory interactionFieldRun
Ancestors interactionFieldNative fieldJournalExecution framedFuture fieldRegraftFlight
          replyProtocolExecution replyProtocolService replyProtocolObservation
          dependentFrameDemand list pair option pred_set

(* Each turn polls at its own fact cut. A terminal return cannot authorize
   another reply. The second poll releases either a new ticket or a result. *)
Definition ifw_exchange_def:
  ifw_exchange machine fs past x =
    OPTION_BIND (ifw_call T machine fs past [])
      (λticket. OPTION_MAP (λanswer. (ticket,answer)) (ifw_call F machine fs past [x]))
End

Definition ifw_cons_def:
  ifw_cons turnCert suffixCert = OPTION_BIND turnCert (λv. OPTION_MAP (CONS v) suffixCert)
End

Definition ifw_run_def:
  ifw_run machine (gift : (num # num # num) list) past [] = SOME [] /\
  ifw_run machine gift past ((fs,x)::turns) =
    ifw_cons (ifw_exchange machine (gift ++ fs) past x)
             (ifw_run machine gift (past ++ [x]) turns)
End

(* This computation walks source code and checks the expected head shape.
   No recipient is presumed to retain facts from a preceding turn. *)
Definition ifw_plan_turn_def:
  ifw_plan_turn G env a p flight r need past fs x =
    case rpo_describe G env p past of SOME (RPOField addr,ds) =>
      (case rpo_describe G env p (past ++ [x]) of NONE => NONE | SOME (ev,es) =>
       SOME (df_missing fs (need ++ ds ++ es),
             (ff_render a past p flight r (RPOOpen (RPOField addr)),
              ff_render a (past ++ [x]) p flight r (RPOOpen ev))))
    | _ => NONE
End

Definition ifw_discharge_def:
  ifw_discharge gift NONE = NONE /\
  ifw_discharge gift (SOME (debt,out)) =
    if set debt SUBSET set gift then SOME out else NONE
End

Definition ifw_join_def:
  ifw_join turnCert suffixCert =
    OPTION_BIND turnCert (λ(debt,v).
      OPTION_MAP (λ(more,vs). (nub (debt ++ more), v::vs)) suffixCert)
End

Definition ifw_plan_def:
  ifw_plan G env a p flight r need past [] = SOME ([],[]) /\
  ifw_plan G env a p flight r need past ((fs,x)::turns) =
    ifw_join (ifw_plan_turn G env a p flight r need past fs x)
             (ifw_plan G env a p flight r need (past ++ [x]) turns)
End

Triviality ifw_pay_both:
  set (df_missing fs (need ++ ds ++ es)) SUBSET set gift <=>
    (set (need ++ ds) SUBSET set (gift ++ fs) /\
     set (need ++ es) SUBSET set (gift ++ fs))
Proof simp[SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

Triviality ifw_any_result[simp]:
  ifw_kind F ev
Proof Cases_on `ev` >> simp[]
QED

Theorem ifw_exchange_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
  ifw_exchange (fj_machine a p flight) (gift ++ fs) past x =
    ifw_discharge gift (ifw_plan_turn G env a p flight r need past fs x)
Proof
  strip_tac >> drule ifw_call_exact >> disch_then (fn th =>
    rewrite_tac[ifw_exchange_def,th,APPEND_NIL,ifw_plan_turn_def]) >>
  Cases_on `rpo_describe G env p past` >> simp[ifw_discharge_def] >>
  PairCases_on `x'` >> Cases_on `x'0` >> simp[ifw_discharge_def] >>
  Cases_on `rpo_describe G env p (past ++ [x])` >> simp[ifw_discharge_def] >>
  TRY (PairCases_on `x'`) >>
  rw[ifw_discharge_def,ifw_pay_both] >> gvs[] >> metis_tac[]
QED

Theorem ifw_join_paid:
  ifw_discharge gift (ifw_join turnCert suffixCert) =
     ifw_cons (ifw_discharge gift turnCert) (ifw_discharge gift suffixCert)
Proof
  Cases_on `turnCert` >> simp[ifw_discharge_def,ifw_join_def,ifw_cons_def] >>
  PairCases_on `x` >> Cases_on `suffixCert` >>
  simp[ifw_discharge_def,ifw_cons_def] >> TRY (PairCases_on `x`) >>
  simp[ifw_discharge_def,ifw_cons_def,EXTENSION,MEM_nub] >>
  rw[] >> gvs[SUBSET_DEF,MEM_nub] >> metis_tac[]
QED

(* Least uniform donation and the entire successful byte transcript for a
   finite dialogue, even when consecutive recipients do not share a cut. *)
Theorem ifw_run_exact:
  !turns past. frg_flight flight a = SOME (G,env,origin,r,need) ==>
  ifw_run (fj_machine a p flight) gift past turns =
    ifw_discharge gift (ifw_plan G env a p flight r need past turns)
Proof
  Induct >- simp[ifw_run_def,ifw_plan_def,ifw_discharge_def] >>
  simp[FORALL_PROD,ifw_run_def,ifw_plan_def,ifw_join_paid] >> metis_tac[ifw_exchange_exact]
QED

Theorem ifw_least_common_donation:
  !turns debt trace. frg_flight flight a = SOME (G,env,origin,r,need) /\
  ifw_plan G env a p flight r need past turns = SOME (debt,trace) ==>
  !gift out. ifw_run (fj_machine a p flight) gift past turns = SOME out <=>
     set debt SUBSET set gift /\ out = trace
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  drule ifw_run_exact >> disch_then (fn th => rewrite_tac[th]) >>
  simp[ifw_discharge_def] >> rw[] >> metis_tac[]
QED

Theorem ifw_structurally_blocked:
  !turns. frg_flight flight a = SOME (G,env,origin,r,need) ==>
  (ifw_plan G env a p flight r need past turns = NONE <=>
   !gift. ifw_run (fj_machine a p flight) gift past turns = NONE)
Proof
  gen_tac >> strip_tac >> drule ifw_run_exact >> disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `ifw_plan G env a p flight r need past turns` >> simp[ifw_discharge_def] >>
  PairCases_on `x` >> simp[ifw_discharge_def] >> qexists_tac `x0` >> simp[]
QED

(* A caller can check this relation against the deployed worker one request
   at a time. Each turn uses the incoming journal twice and publishes the
   proposed value only once the second response has a successful tag. *)
Definition ifw_execution_def:
  (ifw_execution a p flight gift past [] trace <=> trace = []) /\
  (ifw_execution a p flight gift past ((fs,x)::turns) trace <=>
    ?ticket answer more. trace = (ticket,answer)::more /\
      AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) []
        (rp_archive a past p flight))) vat_wire_v (LIST_TYPE NUM ticket) /\
      ifw_open T ticket /\
      AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) [x]
        (rp_archive a past p flight))) vat_wire_v (LIST_TYPE NUM answer) /\
      ifw_open F answer /\ ifw_execution a p flight gift (past ++ [x]) turns more)
End

Theorem ifw_execution_exact:
  !turns past trace. ifw_execution a p flight gift past turns trace <=>
    ifw_run (fj_machine a p flight) gift past turns = SOME trace
Proof
  Induct >- simp[ifw_execution_def,ifw_run_def] >> simp[FORALL_PROD] >>
  simp[ifw_execution_def,translated_reply_words,GSYM fj_machine_def,ifw_run_def,
       ifw_cons_def,ifw_exchange_def,ifw_call_def,LET_THM] >>
  rpt gen_tac >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem ifw_transcript_funded:
  !turns debt trace. frg_flight flight a = SOME (G,env,origin,r,need) /\
  ifw_plan G env a p flight r need past turns = SOME (debt,trace) ==>
  !gift out. ifw_execution a p flight gift past turns out <=>
     set debt SUBSET set gift /\ out = trace
Proof simp[ifw_execution_exact] >> metis_tac[ifw_least_common_donation]
QED
