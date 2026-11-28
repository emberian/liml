Theory conversionScriptShape
Ancestors
  dependentFrameStatus dependentFrame dependentFrameWarrant dependentFrameKey
  list arithmetic

(* Only an admitted emitter can commit one of the three successful tags.
   Preparation, pending donor reports and missing facts have distinct shapes. *)
Triviality csw_emitted:
  (tag = 1 \/ tag = 5 \/ tag = 7) /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = tag::rest ==>
  df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
  df_emit ph k mode i old ds vs start pre post l w a = tag::rest
Proof
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM] df_prepare_tags) >>
  strip_tac >> simp[df_run_def,LET_THM,df_pending_def,df_facts_report_def] >>
  rw[] >> gvs[]
QED

Triviality csw_prepared_tape:
  df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B = [1] ==>
  k <> 0 /\ df_tape_ok ph k tape mode i old ds vs start pre post l r w
Proof simp[df_prepare_def,LET_THM] >> rw[] >> gvs[]
QED

Theorem csw_raw_capture:
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = 5::rest ==>
  ph = 0 /\ k <> 0 /\ LENGTH rest = k
Proof
  strip_tac >> drule (Q.INST [`tag` |-> `5`] csw_emitted |> SIMP_RULE (srw_ss()) []) >>
  strip_tac >> imp_res_tac csw_prepared_tape >>
  fs[df_emit_def,df_value_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[df_prefix_length]
QED

Theorem csw_raw_issue:
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = 7::rest ==>
  ph = 2 /\ k <> 0 /\ LENGTH tape = k /\ LENGTH rest = 6
Proof
  strip_tac >> drule (Q.INST [`tag` |-> `7`] csw_emitted |> SIMP_RULE (srw_ss()) []) >>
  strip_tac >> imp_res_tac csw_prepared_tape >>
  fs[df_emit_def,df_value_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[df_tape_ok_def,df_offer_def,LET_THM]
QED

Theorem csw_raw_terminal:
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = 1::rest ==>
  rest = [] \/ LENGTH rest = 9
Proof
  strip_tac >> drule (Q.INST [`tag` |-> `1`] csw_emitted |> SIMP_RULE (srw_ss()) []) >>
  strip_tac >> fs[df_emit_def] >>
  BasicProvers.every_case_tac >> gvs[df_value_def,df_offer_def,LET_THM]
QED
