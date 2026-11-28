Theory conversionScriptTypedExecution
Ancestors
  conversionScriptSource conversionScriptExecution conversionScriptRefinement conversionScriptWire
  conversionScriptResume conversionScriptPacket conversionScriptFrame conversionScriptMachine conversionScriptMap
  conversionSource conversionSourceFrame conversionSourceFrameErasure
  conversionSourceCode requestMoveExecution vatTranslation openImage list option pair

Triviality cst_op_valid:
  csw_valid_action (csw_encode_op op) <=> csw_operation_ok op
Proof
  Cases_on `csw_operation_ok op` >> simp[csw_valid_action_def] >>
  Cases_on `op` >> gvs[csw_operation_ok_def] >>
  Cases_on `b` >> gvs[csw_encode_op_def,csw_decode_op_def,csw_parse_growth_def]
QED

Theorem cst_compiled_source_ok:
  !p. csw_source_ok (csm_program cst_action p) <=> csm_program_ok cst_action_ok p
Proof Induct >> simp[csw_source_ok_def,cst_action_def,cst_action_ok_def,cst_op_valid]
QED

(* A path may arrive after the latest frame has received a new fact table.
   Compare the archived bytes at both ends of each edge. The receiver still
   checks that the recorded origin belonged to the selected historical cut. *)
Definition cst_log_def:
  cst_log hs [] = T /\
  cst_log [] (event::es) = F /\
  cst_log (h::hs) ((ph,op,origin,next)::es) =
    (cst_frame next = cst_frame h /\ cst_action_ok op /\
     (?old. cs_at ph hs = SOME old /\ cst_frame old = cst_frame origin) /\
     cst_log hs es)
End

Triviality cst_fetch_map:
  !hs i. oi_fetch (MAP f hs) i = OPTION_MAP f (oi_fetch hs i)
Proof Induct >> simp[oi_fetch_def] >> Cases_on `i` >> simp[oi_fetch_def]
QED

Triviality cst_select_frame:
  cs_at ph (MAP cst_frame hs) = OPTION_MAP cst_frame (cs_at ph hs)
Proof Cases_on `ph` >> simp[cs_at_def,cst_fetch_map]
QED

Theorem cst_log_exact:
  !es hs. csw_path_ok (MAP cst_frame hs) (MAP (csm_event cst_frame cst_action) es) <=>
          cst_log hs es
Proof
  Induct >- simp[csw_path_ok_def,cst_log_def] >>
  gen_tac >> PairCases_on `h` >> Cases >>
  simp[csw_path_ok_def,cst_log_def,cst_action_def,cst_action_ok_def,cst_op_valid,
       cst_select_frame,OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem cst_checkpoint:
  csm_state_ok cst_ok ready st /\ st.cs_history <> [] /\ cst_log st.cs_history st.cs_path ==>
  csw_state_ok (csm_state cst_frame cst_action st)
Proof
  rw[csm_state_ok_def,csw_state_ok_def,csm_state_def,cst_log_exact,NULL_EQ] >>
  gvs[EVERY_MAP,EVERY_MEM,csw_valid_frame_def] >> metis_tac[cst_fields,IS_SOME_DEF]
QED

(* The returned PC selects the literal unexecuted suffix of the original
   compiled code. Every other result field is fixed by the typed evaluator. *)
Theorem translated_cst_source:
  csm_program_ok cst_action_ok p /\ csm_state_ok cst_ok (λf. f.sdf_facts = fs) st /\
  st.cs_history <> [] /\ cst_log st.cs_history st.cs_path /\
  cs_eval sdf_read sdf_retry_act p st = (status,next) ==>
  let code = csc_compile (csm_program cst_action p);
      initial = csm_state cst_frame cst_action st;
      final = csm_state cst_frame cst_action next;
      outcome = csm_status cst_action status in
    ?pc. csw_admit pc code final /\
      csw_drive csw_read (csw_act fs) code initial = (outcome,final,DROP pc code) /\
      !out. AppReturns (LIST_TYPE NUM (33::csw_packet fs 0 code initial)) vat_wire_v
               (LIST_TYPE NUM out) <=> out = csw_reply outcome pc code final
Proof
  simp[LET_THM,translated_csw_words] >> strip_tac >>
  `csw_state_ok (csm_state cst_frame cst_action st)` by metis_tac[cst_checkpoint] >>
  `csw_source_ok (csm_program cst_action p)` by simp[cst_compiled_source_ok] >>
  `cs_eval csw_read (csw_act fs) (csm_program cst_action p)
        (csm_state cst_frame cst_action st) =
      (csm_status cst_action status,csm_state cst_frame cst_action next)`
    by simp[conversionScriptSourceTheory.cst_eval] >>
  drule_all csw_source_reply >> disch_then (qspec_then `fs` strip_assume_tac) >> gvs[] >>
  qexists_tac `LENGTH (csc_compile (csm_program cst_action p)) - LENGTH rest` >>
  simp[EQ_SYM_EQ] >>
  irule (SIMP_RULE (srw_ss()) [DROP_0] (Q.INST [`pc` |-> `0`] csw_checkpoint_preserved)) >>
  simp[csw_compiled_admit] >> metis_tac[]
QED
