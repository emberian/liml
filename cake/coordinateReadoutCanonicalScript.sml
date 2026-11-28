Theory coordinateReadoutCanonical
Ancestors coordinateReadoutService coordinateReadoutWords dependentCoordinateReadout
          residentChartWire residentChartCallWords residentChartTermWords
          conversionScriptRows dependentFrameWords dependentFrame dependentCoordinate
          dependentCoordinateFiber dependentCoordinateAuthority dependentCoordinateProgram
          list option pair sum pred_set

Theorem dck_read_refusal_shape:
  dck_read k image domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B = INL denied ==>
  denied = [0] \/ ?rest. denied = 6::rest
Proof
  simp[dck_read_def,dck_gate_def,LET_THM,AllCaseEqs(),df_facts_report_def] >>
  rw[] >> gvs[]
QED

Triviality dck_verdict_tags:
  dck_result_words verdict <> [0] /\ dck_result_words verdict <> [2] /\
  dck_result_words verdict <> 6::rest
Proof Cases_on `verdict` >> simp[dck_result_words_def]
QED

Theorem dck_call_verdict:
  dck_call k action image scope domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B = dck_result_words verdict <=>
  action = 1 /\ dck_read k image domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B = INR verdict
Proof
  Cases_on `dck_read k image domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B` >>
  simp[dck_call_def] >> rw[] >> metis_tac[dck_read_refusal_shape,dck_verdict_tags]
QED

Theorem dck_wire_packet:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope domain channels history
                (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
  dck_wire (dck_packet k obs fs image) =
  dck_call k 1 image scope domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B
Proof
  `dc_parse_term (dc_pack_term k) = SOME k` by simp[dc_parse_term_exact] >>
  simp[dck_wire_def,dck_packet_def,
       SIMP_RULE (srw_ss()) [LET_THM] dc_wire_return,LET_THM]
QED

(* Starting from arbitrary bytes, every observable verdict binds one
   canonically encoded continuation, return call and original issued frame. *)
Theorem dck_wire_verdict:
  dck_wire ws = dck_result_words verdict <=>
  ?k obs fs scope domain channels history n wit m sel old fresh ds ss vs s pre post l r w B.
    let image = dc_image scope domain channels history
                (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
      ws = dck_packet k obs fs image /\ m <= 2 /\ LENGTH wit = n + 6 /\
      dck_read k image domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B = INR verdict
Proof
  simp_tac bool_ss [LET_THM] >> reverse eq_tac
  >- (rpt strip_tac >> gvs[] >>
      simp[SIMP_RULE (srw_ss()) [LET_THM] dck_wire_packet,dck_call_verdict]) >>
  Cases_on `csw_get_block ws` >- (simp[dck_wire_def] >> metis_tac[dck_verdict_tags]) >>
  PairCases_on `x` >> Cases_on `dc_parse_term x0` >- (simp[dck_wire_def] >> metis_tac[dck_verdict_tags]) >>
  simp[dck_wire_def] >> strip_tac >>
  `dck_result_words verdict <> [2]` by simp[dck_verdict_tags] >>
  mp_tac (Q.INST [`out` |-> `dck_result_words verdict`, `serve` |-> `dck_call x`, `ws` |-> `x1`] dc_wire_exact) >>
  asm_simp_tac (srw_ss()) [dck_call_verdict] >> strip_tac >>
  fs[csw_get_block_exact,dc_parse_term_exact] >> metis_tac[dck_packet_def]
QED

(* No changes of observer, evidence or source bytes can be hidden by the
   length framing. Observations and fact tables retain their order. *)
Theorem dck_packet_injective:
  dck_packet k obs fs image = dck_packet k' obs' fs' image' <=>
  k = k' /\ obs = obs' /\ fs = fs' /\ image = image'
Proof
  reverse eq_tac >- (strip_tac >> gvs[]) >>
  simp_tac bool_ss [dck_packet_def] >>
  disch_then (mp_tac o AP_TERM ``csw_get_block``) >> simp[] >> strip_tac >>
  `dc_parse_term (dc_pack_term k') = SOME k` by simp[dc_parse_term_exact] >>
  `dc_parse_term (dc_pack_term k') = SOME k'` by simp[dc_parse_term_exact] >>
  `dc_read_call (dc_return_packet obs' fs' image') = SOME (1,obs,fs,image)` by metis_tac[dc_read_call_return] >>
  gvs[]
QED

(* A single return value, a shared undefined projection and agreement on a
   refused response all satisfy the same criterion over genuine old runs. *)
Theorem dck_wire_common:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope domain channels history
          (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      xs = dc_candidates ctx domain channels obs;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B
  in
    (dck_wire (dck_packet k obs fs image) = 14 :: dck_option_words v <=>
     channels <> [] /\ dc_chart_ok domain channels obs /\
     df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
     set (dc_observation_facts image obs) SUBSET set fs /\ xs <> [] /\
     !x. MEM x xs ==> dcp_eval k (respond x :: ctx x) = v)
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `14 :: dck_option_words v = dck_result_words (DCKCommon v)` by simp[dck_result_words_def] >>
  asm_simp_tac (srw_ss()) [SIMP_RULE (srw_ss()) [LET_THM] dck_wire_packet,
       dck_call_verdict,SIMP_RULE (srw_ss()) [LET_THM] dck_read_common]
QED
