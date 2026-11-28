Theory conversionFunctionExecutionNative
Ancestors
  conversionFunctionLink conversionFunctionLinkView conversionFunctionLinkSyntax
  conversionFunction conversionFunctionExecution conversionFunctionPackage
  conversionFunctionPackageTyping conversionFunctionValue conversionFunctionPackageTotal
  conversionScriptTypedExecution conversionScriptExecution conversionScriptWire
  conversionScriptMap conversionScriptRefinement conversionSourceFrameErasure
  conversionSourceFrame conversionSourceCode conversionSource
  list option pair arithmetic

(* An application receives a new budget and an empty application trace. The
   carried live history retains its newest-first order, with closed-over
   frames after it. Authority comes from this receiving call. *)
Definition cfe_code_def:
  cfe_code n m tree =
    csc_compile (csm_program cst_action (cfl_link n m tree))
End

Definition cfe_initial_def:
  cfe_initial fs live pool fuel = cfl_raw (sdf_attach fs live) pool [] fuel
End

Definition cfe_packet_def:
  cfe_packet fs live pool fuel tree =
    33 :: csw_packet fs 0 (cfe_code (LENGTH live) (LENGTH pool) tree)
      (csm_state cst_frame cst_action (cfe_initial fs live pool fuel))
End

Definition cfe_actions_def[simp]:
  cfe_actions CFStop = T /\
  cfe_actions (CFNext r op k) = (cst_action_ok op /\ cfe_actions k) /\
  cfe_actions (CFCase r i v t e) = (cfe_actions t /\ cfe_actions e)
End

Theorem cfe_link_actions:
  !t n m. csm_program_ok cst_action_ok (cfl_link n m t) = cfe_actions t
Proof Induct >> simp[cfl_link_def]
QED

Triviality cfe_attach_length[simp]:
  LENGTH (sdf_attach fs live) = LENGTH live /\ (sdf_attach fs live = [] <=> live = [])
Proof Cases_on `live` >> simp[sdf_attach_def]
QED

Triviality cfe_initial_ok:
  live <> [] /\ EVERY cst_ok live /\ EVERY cst_ok pool ==>
  csm_state_ok cst_ok (λf. f.sdf_facts = fs) (cfe_initial fs live pool fuel) /\
  (cfe_initial fs live pool fuel).cs_history <> [] /\
  cst_log (cfe_initial fs live pool fuel).cs_history (cfe_initial fs live pool fuel).cs_path
Proof
  Cases_on `live` >> simp[cfe_initial_def,cfl_raw_def,csm_state_ok_def,cst_ok_def,
                          sdf_attach_def,cst_log_def,EVERY_APPEND]
QED

(* Every lexical execution determines the actual worker's complete receipt.
   The state named next retains the full physical history. Its logical view
   exposes the relative/captured labels at the depth of each success. *)
Definition cfe_receipt_def:
  cfe_receipt fs live pool fuel tree packet <=>
  ?pc status next.
    cfl_exec sdf_read sdf_retry_act pool tree
      (cfl_view (LENGTH pool) (cfe_initial fs live pool fuel)) =
      cfl_result (LENGTH pool) (status,next) /\
    csw_admit pc (cfe_code (LENGTH live) (LENGTH pool) tree)
      (csm_state cst_frame cst_action next) /\
    csw_drive csw_read (csw_act fs) (cfe_code (LENGTH live) (LENGTH pool) tree)
      (csm_state cst_frame cst_action (cfe_initial fs live pool fuel)) =
        (csm_status cst_action status,csm_state cst_frame cst_action next,
         DROP pc (cfe_code (LENGTH live) (LENGTH pool) tree)) /\
    !out. AppReturns (LIST_TYPE NUM packet) vat_wire_v
        (LIST_TYPE NUM out) <=>
      out = csw_reply (csm_status cst_action status) pc
        (cfe_code (LENGTH live) (LENGTH pool) tree) (csm_state cst_frame cst_action next)
End

Triviality cfe_lexical_result:
  live <> [] /\ cfl_scoped (LENGTH pool) tree ==>
  cfl_result (LENGTH pool)
      (cs_eval sdf_read sdf_retry_act (cfl_link (LENGTH live) (LENGTH pool) tree)
         (cfe_initial fs live pool fuel)) =
    cfl_exec sdf_read sdf_retry_act pool tree
         (cfl_view (LENGTH pool) (cfe_initial fs live pool fuel))
Proof
  strip_tac >>
  mp_tac (Q.ISPECL [`sdf_read`,`sdf_retry_act`,`pool:sdf_frame list`,
    `tree:sdf_action cf_tree`,`sdf_attach fs live`,`[]:(cs_phase # sdf_action # sdf_frame # sdf_frame) list`,`fuel:num`]
    (Q.GENL [`read`,`act`,`pool`] cfl_link_correct)) >>
  simp[cfe_initial_def]
QED

Theorem translated_cfe_link:
  live <> [] /\ EVERY cst_ok live /\ EVERY cst_ok pool /\
  cfe_actions tree /\ cfl_scoped (LENGTH pool) tree ==>
  cfe_receipt fs live pool fuel tree (cfe_packet fs live pool fuel tree)
Proof
  simp[cfe_receipt_def] >> strip_tac >>
  Cases_on `cs_eval sdf_read sdf_retry_act (cfl_link (LENGTH live) (LENGTH pool) tree)
    (cfe_initial fs live pool fuel)` >>
  `cfl_exec sdf_read sdf_retry_act pool tree (cfl_view (LENGTH pool)
    (cfe_initial fs live pool fuel)) = cfl_result (LENGTH pool) (q,r)`
    by metis_tac[cfe_lexical_result] >>
  mp_tac (Q.ISPECL [`cfl_link (LENGTH (live:sdf_frame list)) (LENGTH (pool:sdf_frame list)) (tree:sdf_action cf_tree)`,
      `cfe_initial fs live pool fuel:(sdf_action,sdf_frame) cs_state`,`fs:(num # num # num) list`,
      `q:(sdf_action,num list) cs_status`,`r:(sdf_action,sdf_frame) cs_state`]
      (Q.GENL [`p`,`st`,`fs`,`status`,`next`] translated_cst_source)) >>
  simp[cfe_link_actions,cfe_initial_ok,LET_THM,cfe_packet_def,cfe_code_def] >>
  metis_tac[]
QED

(* Checking the incoming package types and their independent lexical
   scopes precedes staged application. Only a computed script becomes a
   worker packet. Staging depth is separate from native effect fuel. *)
Definition cfe_call_ok_def:
  cfe_call_ok fn arg =
    case fc_value_type (SND arg) of NONE => F | SOME A =>
      fcp_well fn (FCArrow A FCScriptTy) /\ fcp_well arg A
End

Theorem cfe_call_ok_types:
  cfe_call_ok fn arg <=>
  ?A. fcp_well fn (FCArrow A FCScriptTy) /\ fcp_well arg A
Proof
  Cases_on `arg` >> Cases_on `fc_value_type r` >>
  simp[cfe_call_ok_def,fcp_well_def] >> metis_tac[]
QED

Triviality cfe_call_scoped:
  cfe_call_ok fn arg /\ fcp_apply fn arg (pool,FCCode tree) ==>
  cfl_scoped (LENGTH pool) tree
Proof
  Cases_on `fn` >> Cases_on `arg` >> simp[cfe_call_ok_types,fcp_well_def] >>
  metis_tac[fcp_apply_scoped,fcp_value_ok_def]
QED

Definition cfe_prepare_def:
  cfe_prepare depth fn arg fs live fuel =
    if ~cfe_call_ok fn arg \/ NULL live \/ ~EVERY cst_ok live then NONE else
    case fcp_run depth fn arg of
      SOME (pool,FCCode tree) =>
        (if EVERY cst_ok pool /\ cfe_actions tree
         then SOME (cfe_packet fs live pool fuel tree) else NONE)
    | _ => NONE
End

Triviality cfe_prepared_application:
  fcp_run depth fn arg = SOME (pool,v) ==> fcp_apply fn arg (pool,v)
Proof Cases_on `fn` >> Cases_on `arg` >> metis_tac[fcp_run_matches]
QED

Theorem translated_cfe_prepare:
  cfe_prepare depth fn arg fs live fuel = SOME packet ==>
    ?pool tree. fcp_apply fn arg (pool,FCCode tree) /\
      cfe_receipt fs live pool fuel tree packet
Proof
  simp[cfe_prepare_def,AllCaseEqs(),NULL_EQ] >> rw[] >> gvs[combinTheory.o_DEF,ETA_AX] >>
  metis_tac[cfe_prepared_application,cfe_call_scoped,translated_cfe_link]
QED

Triviality cfe_script_value:
  fcp_well (pool,v) FCScriptTy ==> ?t. v = FCCode t
Proof Cases_on `v` >> simp[fcp_well_def,fc_value_type_def,AllCaseEqs()]
QED

(* Every well-typed incoming function and argument compute a script. At
   every sufficiently large staging bound this either rejects a malformed
   primitive or yields the very packet with the lexical execution's result. *)
Theorem translated_cfe_typed_call:
  fcp_well (fp,fn) (FCArrow A FCScriptTy) /\ fcp_well (xp,arg) A /\
  live <> [] /\ EVERY cst_ok live /\ EVERY cst_ok (fp ++ xp) ==>
  ?k tree. fcp_apply (fp,fn) (xp,arg) (fp ++ xp,FCCode tree) /\
    !depth. k <= depth ==>
      if cfe_actions tree then
        (cfe_prepare depth (fp,fn) (xp,arg) fs live fuel =
           SOME (cfe_packet fs live (fp ++ xp) fuel tree) /\
         cfe_receipt fs live (fp ++ xp) fuel tree (cfe_packet fs live (fp ++ xp) fuel tree))
      else cfe_prepare depth (fp,fn) (xp,arg) fs live fuel = NONE
Proof
  strip_tac >>
  `cfe_call_ok (fp,fn) (xp,arg)` by metis_tac[cfe_call_ok_types] >>
  drule_all fcp_received_total >> strip_tac >>
  drule cfe_script_value >> strip_tac >> gvs[] >>
  `cfl_scoped (LENGTH (fp ++ xp)) t` by metis_tac[cfe_call_scoped] >>
  qexistsl_tac [`k`,`t`] >> simp[] >> rpt strip_tac >>
  simp[cfe_prepare_def,NULL_EQ] >> rw[] >> gvs[combinTheory.o_DEF,ETA_AX] >>
  irule translated_cfe_link >> simp[]
QED
