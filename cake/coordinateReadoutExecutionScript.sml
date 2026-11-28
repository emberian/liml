Theory coordinateReadoutExecution
Ancestors residentChartExecution requestMoveExecution vatTranslation vatWire
          dependentCoordinatePredicates dependentCoordinateObservability
          coordinateReadoutCanonical coordinateReadoutService coordinateReadoutWords dependentCoordinateReadout
          dependentCoordinate dependentCoordinateProgram
          dependentCoordinateFiber dependentCoordinateAuthority residentChartWire
          dependentFrame dependentFrameDemand dependentFrameWords list option pair pred_set

Theorem translated_dck_words:
  AppReturns (LIST_TYPE NUM (35::payload)) vat_wire_v (LIST_TYPE NUM out) <=>
  dck_wire payload = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

(* An arbitrary word-level invocation yielding a verdict determines a
   complete observer, report, live fact set and self-contained issued frame. *)
Theorem translated_dck_wire_verdict =
  REWRITE_RULE [GSYM translated_dck_words] dck_wire_verdict

Theorem translated_dck_call:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
  (AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v (LIST_TYPE NUM out) <=>
   dck_call k 1 image scope roster channels history obs fs
              n wit m sel old fresh ds ss vs s pre post l r w B = out)
Proof simp[LET_THM,translated_dck_words,SIMP_RULE (srw_ss()) [LET_THM] dck_wire_packet]
QED

Theorem translated_dck_gate:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      valid = (channels <> [] /\ dc_chart_ok roster channels obs /\
               df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1]) in
  dck_gate valid image obs fs = SOME reason ==>
  AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v (LIST_TYPE NUM reason)
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_call,dck_call_def,dck_read_def] >>
  rw[] >> gvs[]
QED

Theorem translated_dck_verdict:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B in
  (AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v
       (LIST_TYPE NUM (dck_result_words verdict)) <=>
   channels <> [] /\ dc_chart_ok roster channels obs /\
   df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
   set (dc_observation_facts image obs) SUBSET set fs /\
   dck_classify (dck_signature k ctx respond) (dc_candidates ctx roster channels obs) = verdict)
Proof simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_call,
           dck_call_verdict,SIMP_RULE (srw_ss()) [LET_THM] dck_read_exact]
QED

Theorem translated_dck_empty =
  SIMP_RULE (srw_ss()) [LET_THM,dck_empty_iff,dck_result_words_def]
    (Q.INST [`verdict` |-> `DCKEmpty`] translated_dck_verdict)

(* Common NONE is an actual shared abstention. The nonempty fiber supplies
   a candidate even in this case. Row zero contains its live return at fs. *)
Theorem translated_dck_common =
  SIMP_RULE (srw_ss()) [LET_THM,dck_common_iff,dck_result_words_def,dck_signature_def]
    (Q.INST [`verdict` |-> `DCKCommon v`] translated_dck_verdict)

Theorem translated_dck_clash =
  SIMP_RULE (srw_ss()) [LET_THM,dck_clash_iff,dck_result_words_def,dck_signature_def]
    (Q.INST [`verdict` |-> `DCKClash x vx y vy`] translated_dck_verdict)

(* The wire returns the first dissenting survivor after the first candidate.
   Both witnesses reproduce every reported measurement on the archived chart. *)
Theorem translated_dck_clash_witnesses:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B in
  AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v
       (LIST_TYPE NUM (dck_result_words (DCKClash x vx y vy))) ==>
  MEM x roster /\ MEM y roster /\ dcp_eval k (respond x::ctx x) = vx /\
  dcp_eval k (respond y::ctx y) = vy /\ vx <> vy /\
  !i z. MEM (i,z) obs ==> dc_read ctx x channels i = SOME z /\ dc_read ctx y channels i = SOME z
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_verdict] >>
  rpt strip_tac >> imp_res_tac dck_candidate_clash >> fs[dck_signature_def]
QED

(* Measurement facts name the exact sealed image. A changed archive therefore
   carries its own measurement obligation even when the report is unchanged. *)
Theorem translated_dck_saved_fiber_growth:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = λroster. dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B in
  let common = λroster. AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs (image roster)))
                   vat_wire_v (LIST_TYPE NUM (dck_result_words (DCKCommon v))) in
  common initial /\ dc_chart_ok (initial ++ born) channels obs /\
  set (dc_observation_facts (image (initial ++ born)) obs) SUBSET set fs ==>
  (common (initial ++ born) <=>
   !x. MEM x born /\ (!i z. MEM (i,z) obs ==> dc_read ctx x channels i = SOME z) ==>
       dck_signature k ctx respond x = v)
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_verdict,dck_common_iff,
       dc_candidates_def,FILTER_APPEND_DISTRIB,MEM_FILTER,EVERY_MEM,FORALL_PROD] >>
  metis_tac[]
QED

Triviality dck_live_demands:
  (!f. MEM f needs ==> (MEM f fs <=> MEM f gs)) ==>
  df_missing fs needs = df_missing gs needs
Proof simp[df_missing_def,rich_listTheory.FILTER_EQ,MEM_nub]
QED

Triviality dck_scan_local:
  !xs anchor v. (!x. MEM x xs ==> p x = q x) ==>
  dck_scan p anchor v xs = dck_scan q anchor v xs
Proof Induct >> simp[dck_scan_def] >> rw[] >> metis_tac[]
QED

Triviality dck_classify_local:
  (!x. MEM x xs ==> p x = q x) ==> dck_classify p xs = dck_classify q xs
Proof Cases_on `xs` >> simp[dck_classify_def] >> rw[] >> metis_tac[dck_scan_local]
QED

(* Two receiver cuts need agree only on the measurement warrants and the
   facts requested by replies that match those measurements. This applies to
   the entire returned word list, including refusals and missing-fact lists. *)
Theorem translated_dck_cut_local:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      need = λx. df_required 3 m sel old fresh ds ss vs s pre post l r w x B in
  (!f. MEM f (dc_observation_facts image obs) ==> (MEM f fs <=> MEM f gs)) /\
  (!x f. MEM x (dc_candidates ctx roster channels obs) /\ MEM f (need x) ==>
         (MEM f fs <=> MEM f gs)) ==>
  (AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (35::dck_packet k obs gs image)) vat_wire_v (LIST_TYPE NUM out))
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_call] >> strip_tac >> strip_tac >>
  qabbrev_tac `img35 = dc_image scope roster channels history (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)` >>
  qabbrev_tac `ctx = dc_context n wit m sel vs history` >>
  `df_missing fs (dc_observation_facts img35 obs) = df_missing gs (dc_observation_facts img35 obs)`
    by metis_tac[dck_live_demands] >>
  `!x. MEM x (dc_candidates ctx roster channels obs) ==>
    dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B x =
    dck_respond gs n wit m sel old fresh ds ss vs s pre post l r w B x`
    by (rpt strip_tac >> simp[dck_respond_def,df_run_def,LET_THM] >>
        `df_missing fs (df_required 3 m sel old fresh ds ss vs s pre post l r w x B) =
         df_missing gs (df_required 3 m sel old fresh ds ss vs s pre post l r w x B)`
          by (irule dck_live_demands >> metis_tac[]) >> simp[]) >>
  `dck_classify (dck_signature k ctx
       (dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B))
       (dc_candidates ctx roster channels obs) =
   dck_classify (dck_signature k ctx
       (dck_respond gs n wit m sel old fresh ds ss vs s pre post l r w B))
       (dc_candidates ctx roster channels obs)` by
     (irule dck_classify_local >> simp[dck_signature_def]) >>
  qunabbrev_tac `ctx` >> simp[dck_call_def,dck_read_def,dck_gate_def,LET_THM]
QED

Triviality dck_admitted_positive:
  ALL_DISTINCT roster /\ ALL_DISTINCT (MAP FST channels) /\ MEM x roster /\
  allowed (dcz_full ctx channels x) ==>
  ((?obs. dcz_from ctx roster channels x obs /\ allowed obs /\
          dck_classify project (dc_candidates ctx roster channels obs) = DCKCommon v) <=>
   (?i z. dc_read ctx x channels i = SOME z) /\
   !y. MEM y roster /\ dco_extends ctx channels x y ==> project y = v)
Proof
  strip_tac >> eq_tac
  >- metis_tac[dcz_recover_observation] >>
  strip_tac >> qexists_tac `dcz_full ctx channels x` >>
  `dcz_from ctx roster channels x (dcz_full ctx channels x)`
    by metis_tac[dcz_full_possible] >>
  `MEM x (dc_candidates ctx roster channels (dcz_full ctx channels x))`
    by metis_tac[dcz_from_def] >>
  simp[dck_common_iff] >> conj_tac >- metis_tac[MEM] >>
  simp[dcz_full_def,dco_full_profile]
QED

(* An authentic positive packet may omit readings. If the receiver can attest
   every defined reading of x for this exact image, we can quantify over all
   such packets without modifying the cut used to re-run the old callbacks. *)
Theorem translated_dck_positive_complete:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels history
              (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B in
  channels <> [] /\ ALL_DISTINCT roster /\ ALL_DISTINCT (MAP FST channels) /\ MEM x roster /\
  df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
  set (dc_observation_facts image (dcz_full ctx channels x)) SUBSET set fs ==>
  ((?obs. dcz_from ctx roster channels x obs /\
          AppReturns (LIST_TYPE NUM (35::dck_packet k obs fs image)) vat_wire_v
                     (LIST_TYPE NUM (dck_result_words (DCKCommon v)))) <=>
   (?i z. dc_read ctx x channels i = SOME z) /\
   !y. MEM y roster /\ dco_extends ctx channels x y ==>
       dcp_eval k (respond y::ctx y) = v)
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dck_verdict] >>
  strip_tac >> strip_tac >> asm_rewrite_tac[] >>
  qmatch_goalsub_abbrev_tac `dcz_from ctx roster channels` >>
  qabbrev_tac `img35 = dc_image scope roster channels history (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)` >>
  qmatch_goalsub_abbrev_tac `dck_signature k ctx respond` >>
  qspecl_then [`roster`,`channels`,`x`,`ctx`,`λobs. set (dc_observation_facts img35 obs) SUBSET set fs`,
               `dck_signature k ctx respond`,`v`] mp_tac
    (Q.GENL [`roster`,`channels`,`x`,`ctx`,`allowed`,`project`,`v`] dck_admitted_positive) >>
  simp[dck_signature_def,dcz_from_def] >> metis_tac[]
QED
