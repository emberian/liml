Theory dependentFrameExecution
Ancestors
  requestMoveExecution vatTranslation vatWire dependentFrameService dependentFrame
  dependentFlightWire dependentFlightWords dependentFrameWire dependentFrameWords

(* Results quantify over the actual returned words. For a capture or
   an issue, the complete portable successor is the worker's result. *)

Theorem translated_df_capture:
  m <= 2 ==>
  (AppReturns (LIST_TYPE NUM (28::(df_capture_packet nread m sel old fresh donors seams fs vs s pre post l r w a B))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_serve 0 nread [] m sel old fresh donors seams fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_wire_capture,df_service_resume]
QED

Theorem translated_df_reopen:
  m <= 2 ==>
  (AppReturns (LIST_TYPE NUM (28::(df_reopen_packet fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_run 1 nread wit m sel old fresh donors seams fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_wire_reopen,df_service_resume]
QED

Theorem translated_df_grow:
  m <= 2 /\ q <= 2 ==>
  (AppReturns (LIST_TYPE NUM (28::(df_grow_packet m sel more rows rim fs
    (df_frame nread wit q k old fresh donors seams vs s pre post l r w a B)))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_run 1 nread wit m sel old (fresh ++ more) (donors ++ rows) (seams ++ rim) fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_wire_grow,df_service_resume]
QED

Theorem translated_df_issue:
  m <= 2 ==>
  (AppReturns (LIST_TYPE NUM (29::(df_issue_packet fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_serve 2 nread wit m sel old fresh donors seams fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_flight_issue_packet,df_service_resume]
QED

Theorem translated_df_grow_issue:
  m <= 2 /\ q <= 2 ==>
  (AppReturns (LIST_TYPE NUM (29::(df_issue_growth_packet m sel more rows rim fs
    (df_frame nread wit q k old fresh donors seams vs s pre post l r w a B)))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_serve 2 nread wit m sel old (fresh ++ more) (donors ++ rows) (seams ++ rim)
    fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_flight_issue_growth_packet,df_service_resume]
QED

Theorem translated_df_return:
  m <= 2 /\ LENGTH wit = nread + 6 ==>
  (AppReturns (LIST_TYPE NUM (29::(df_return_packet reply fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w 0 B)))) vat_wire_v (LIST_TYPE NUM out) <=>
   df_run 3 nread wit m sel old fresh donors seams fs vs s pre post l r w reply B = out)
Proof simp[worker_returns_exact,vat_wire_def,df_flight_return_packet,df_service_resume]
QED
