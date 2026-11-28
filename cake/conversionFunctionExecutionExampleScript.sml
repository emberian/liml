Theory conversionFunctionExecutionExample
Ancestors
  conversionFunctionExecution conversionFunction conversionFunctionPackage conversionFunctionLink conversionFunctionLinkSyntax
  conversionScriptMap conversionScriptClock conversionScriptFrame conversionScriptMachine
  conversionScriptPacket conversionScriptExecution conversionScriptWire
  conversionScriptRefinement conversionSourceCode conversionSourceFrame
  conversionSource list pair sum option arithmetic

(* The package and its separately authored argument each call their own
   slot zero. Both slots survive installation, behind the receiver's full
   history. The selected slot always holds the opposite clock to the head. *)
Definition fce_live_def:
  fce_live swapped = if swapped then
    [csk_flight T;csk_flight F;csk_captured;csk_open]
  else [csk_flight F;csk_captured;csk_open]
End

Definition fce_pool_def:
  fce_pool = [csk_flight T;csk_flight F]
End

Definition fce_initial_def:
  fce_initial swapped =
    <| cs_history := fce_live swapped ++ fce_pool;
       cs_path := ([] : (cs_phase # num list # num list # num list) list);
       cs_fuel := 1 |>
End

(* The first application closes over its first script. Passing that returned
   function through a higher-order identity keeps its captured script. *)
Definition fce_choice_def:
  fce_choice = FCIf (FCAddr (CFRel CSNow)) 4 2 (FCVar 1) (FCVar 0)
End

Definition fce_local_def:
  fce_local a = FCDo (FCAddr (CFCap 0)) (SDFReturn a)
End

Definition fce_partial_def:
  fce_partial = FCApp (FCLam FCScriptTy (FCLam FCScriptTy fce_choice)) (fce_local 21)
End

Definition fce_pass_def:
  fce_pass = FCApp (FCLam (FCArrow FCScriptTy FCScriptTy) (FCVar 0)) fce_partial
End

Definition fce_leaf_def:
  fce_leaf slot a = CFNext (CFCap slot) (SDFReturn a) CFStop
End

Definition fce_function_def:
  fce_function = FCClosure FCScriptTy fce_choice [FCCode (fce_leaf 0 21)]
End

Definition fce_branches_def:
  fce_branches = CFCase (CFRel CSNow) 4 2 (fce_leaf 0 21) (fce_leaf 1 30)
End

Definition fce_compile_def:
  fce_compile live pool t =
    csc_compile (csm_program cst_action (cfl_link (LENGTH live) (LENGTH pool) t))
End

Definition fce_code_def:
  fce_code swapped = fce_compile (fce_live swapped) fce_pool fce_branches
End

Theorem fce_source_types:
  fc_infer [] fce_pass = SOME (FCArrow FCScriptTy FCScriptTy) /\
  fc_infer [] (fce_local 30) = SOME FCScriptTy
Proof EVAL_TAC
QED

Definition fce_origin_def:
  fce_origin swapped =
    if swapped then CSPast (LENGTH (fce_live swapped))
    else CSPast (LENGTH (fce_live swapped) - 1)
End

Definition fce_finished_def:
  fce_finished swapped =
    csk_record (fce_origin swapped) (csk_actual (~swapped))
      (csk_flight (~swapped)) (csk_receipt (~swapped)) (fce_initial swapped)
End

Theorem fce_clock_slots:
  csw_read (csk_flight F) 4 = SOME 2 /\ csw_read (csk_flight T) 4 = SOME 3 /\
  csk_receipt T = [1;7;0;1;3;12;13;20;21;20] /\
  csk_receipt F = [1;7;0;0;2;12;12;30;30;30]
Proof EVAL_TAC
QED

Theorem fce_opposite_lexical_offer:
  !swapped. HD (fce_initial swapped).cs_history = csk_flight swapped /\
    cs_at (fce_origin swapped) (fce_initial swapped).cs_history = SOME (csk_flight (~swapped)) /\
    fce_origin swapped = (if swapped then CSPast 4 else CSPast 2)
Proof Cases >> EVAL_TAC
QED

(* The persistent vat records its receiving facts in sorted order. *)
Definition fce_grants_def:
  fce_grants = [(0n,7n,12n);(1,7,13);(2,7,20);(2,7,30);(3,7,21)]
End

Theorem fce_return_words:
  !swapped. AppReturns (LIST_TYPE NUM (33::csw_packet fce_grants 0
      (fce_code swapped) (fce_initial swapped))) vat_wire_v
    (LIST_TYPE NUM (csw_reply (CSOK : (num list,num list) cs_status)
      4 (fce_code swapped) (fce_finished swapped)))
Proof Cases >> simp[translated_csw_words] >> EVAL_TAC
QED

Definition fce_revoked_def:
  fce_revoked = FILTER (λf. f <> (1,7,13)) fce_grants
End

Definition fce_denied_def:
  fce_denied = csw_reply (CSRefused (fce_origin F) (csk_actual T) [6;1;1;7;13])
    1 (fce_code F) (fce_initial F with cs_fuel := 0)
End

Theorem fce_revoke_and_retry:
  AppReturns (LIST_TYPE NUM (33::csw_packet fce_revoked 0 (fce_code F) (fce_initial F)))
    vat_wire_v (LIST_TYPE NUM fce_denied) /\
  csk_receive fce_grants 1 fce_denied
    (csw_reply (CSOK : (num list,num list) cs_status) 4 (fce_code F) (fce_finished F))
Proof simp[csk_receive_def,fce_denied_def,translated_csw_words] >> EVAL_TAC
QED

(* The packet is derived from the computed script and its actual merged
   pool. The author never supplies a resolved numeric historical depth. *)
Definition fce_call_def:
  fce_call swapped fs out <=>
    ?fn arg pool branches.
      fc_eval [] fce_pass fn /\ fc_eval [] (fce_local 30) arg /\
      fcp_apply ([csk_flight T],fn) ([csk_flight F],arg) (pool,FCCode branches) /\
      AppReturns (LIST_TYPE NUM (33::csw_packet fs 0
        (fce_compile (fce_live swapped) pool branches)
        (cfl_raw (fce_live swapped) pool [] 1))) vat_wire_v (LIST_TYPE NUM out)
End

Theorem fce_forms_package:
  fc_eval [] fce_partial fce_function /\ fc_eval [] fce_pass fce_function /\
  fc_eval [] (fce_local 30) (FCCode (fce_leaf 0 30)) /\
  fcp_apply ([csk_flight T],fce_function) ([csk_flight F],FCCode (fce_leaf 0 30))
    (fce_pool,FCCode fce_branches)
Proof
  simp[fcp_apply_def,fce_pool_def,fce_function_def,fc_apply_def] >>
  rpt conj_tac >> irule (Q.SPEC `8` fc_run_sound) >> EVAL_TAC
QED

Triviality fce_delivers:
  AppReturns (LIST_TYPE NUM (33::csw_packet fs 0 (fce_code swapped) (fce_initial swapped)))
    vat_wire_v (LIST_TYPE NUM out) ==> fce_call swapped fs out
Proof
  simp[fce_call_def] >> strip_tac >>
  map_every qexists_tac [`fce_function`,`FCCode (fce_leaf 0 30)`,`fce_pool`,`fce_branches`] >>
  gvs[fce_forms_package,fce_code_def,fce_initial_def,cfl_raw_def]
QED

Theorem fce_applied_at_two_receivers:
  (!swapped. fce_call swapped fce_grants
    (csw_reply (CSOK : (num list,num list) cs_status) 4 (fce_code swapped)
      (fce_finished swapped))) /\
  fce_call F fce_revoked fce_denied /\
  csk_receive fce_grants 1 fce_denied
    (csw_reply (CSOK : (num list,num list) cs_status) 4 (fce_code F) (fce_finished F))
Proof metis_tac[fce_delivers,fce_return_words,fce_revoke_and_retry]
QED

(* Copying the argument's local slot zero verbatim would send the idle
   reply to the swap offer. The real worker asks for two different tickets. *)
Theorem fce_unshifted_argument:
  let unshifted = CFCase (CFRel CSNow) 4 2 (fce_leaf 0 21) (fce_leaf 0 30);
      code = fce_compile (fce_live T) fce_pool unshifted
  in AppReturns (LIST_TYPE NUM (33::csw_packet fce_grants 0 code (fce_initial T)))
      vat_wire_v (LIST_TYPE NUM (csw_reply
        (CSRefused (CSPast 3) (csk_actual F) [6;2;2;7;31;3;7;30]) 3 code
        (fce_initial T with cs_fuel := 0)))
Proof simp[LET_THM,translated_csw_words] >> EVAL_TAC
QED
