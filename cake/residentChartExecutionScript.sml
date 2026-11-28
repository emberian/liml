Theory residentChartExecution
Ancestors requestMoveExecution vatTranslation vatWire residentChartService
          residentChartWire residentChartCallWords dependentCoordinate dependentCoordinateFiber
          dependentCoordinateAdmission dependentCoordinateAuthority dependentFrame
          dependentFrameDemand dependentFrameWords dependentFrameService dependentFlightWords list

Theorem translated_dc_words:
  AppReturns (LIST_TYPE NUM (34::payload)) vat_wire_v (LIST_TYPE NUM out) <=>
  dc_wire payload = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem translated_dc_seal:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let archive = df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B in
  (AppReturns (LIST_TYPE NUM (34::dc_seal_packet fs scope roster channels hist archive))
     vat_wire_v (LIST_TYPE NUM out) <=>
   dc_serve 0 (dc_image scope roster channels hist archive)
     scope roster channels hist [] fs n wit m sel old fresh ds ss vs s pre post l r w B = out)
Proof simp[translated_dc_words,dc_wire_def,LET_THM,SIMP_RULE (srw_ss()) [LET_THM] dc_wire_seal]
QED

Theorem translated_dc_return:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels hist
                (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
  (AppReturns (LIST_TYPE NUM (34::dc_return_packet obs fs image)) vat_wire_v (LIST_TYPE NUM out) <=>
   dc_serve 1 image scope roster channels hist obs fs
     n wit m sel old fresh ds ss vs s pre post l r w B = out)
Proof simp[translated_dc_words,dc_wire_def,LET_THM,SIMP_RULE (srw_ss()) [LET_THM] dc_wire_return]
QED

(* This criterion concerns the return of the actual translated closure.
   A current measurement can select an old answer only when it has one
   surviving coordinate and both sets of evidence are live at this cut. *)
Theorem translated_dc_receipt_exact:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope roster channels hist
                (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
  (AppReturns (LIST_TYPE NUM (34::dc_return_packet obs fs image)) vat_wire_v
       (LIST_TYPE NUM (1::key::words)) <=>
   channels <> [] /\ dc_chart_ok roster channels obs /\
   df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
   ?x. dc_candidates (dc_context n wit m sel vs hist) roster channels obs = [x] /\
       df_missing fs (dc_observation_facts image obs ++
         df_required 3 m sel old fresh ds ss vs s pre post l r w x B) = [] /\
       df_run 3 n wit m sel old fresh ds ss fs vs s pre post l r w x B = 1::key::words)
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] translated_dc_return,dca_receipt_exact]
QED

(* An accepted seal can be replayed through the worker's original issue
   operation at the same live cut, byte for byte. *)
Theorem translated_dc_seal_reissues:
  m <= 2 /\ LENGTH wit = n + 6 /\
  AppReturns (LIST_TYPE NUM (34::dc_seal_packet fs scope roster channels hist
    (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)))
    vat_wire_v (LIST_TYPE NUM (11::sealed)) ==>
  AppReturns (LIST_TYPE NUM (29::df_issue_packet fs
    (df_frame n (TAKE n wit) m sel old fresh ds ss vs s pre post l r w 0 B)))
    vat_wire_v (LIST_TYPE NUM (7::df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B))
Proof
  simp[translated_dc_words,worker_returns_exact,vat_wire_def] >>
  metis_tac[dc_seal_reissues_frame]
QED
