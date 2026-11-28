Theory dependentFrameService
Ancestors
  dependentFrame dependentFrameWords list

(* A suspension is a complete executable image. At the transport cut the
   destination has not replied, so canonical issued images store zero in
   the provisional reply slot. The return call supplies the actual reply. *)
Definition df_serve_def:
  df_serve action count witness mode selected old fresh donors seams fs vs s pre post l r w a B =
    case df_run action count witness mode selected old fresh donors seams fs vs s pre post l r w a B of
      [] => []
    | tag::rest =>
      if action = 0 /\ tag = 5 then
        5::df_frame count rest mode selected old fresh donors seams vs s pre post l r w a B
      else if action = 2 /\ tag = 7 then
        7::df_frame count (witness ++ rest) mode selected old fresh donors seams vs s pre post l r w 0 B
      else tag::rest
End

Theorem df_service_capture:
  df_run 0 n [] m k old fresh donors seams fs vs s pre post l r w a B = 5::partial ==>
  df_serve 0 n [] m k old fresh donors seams fs vs s pre post l r w a B =
    5::df_frame n partial m k old fresh donors seams vs s pre post l r w a B
Proof simp[df_serve_def]
QED

Theorem df_service_issue:
  df_run 2 n witness m k old fresh donors seams fs vs s pre post l r w a B = 7::offer ==>
  df_serve 2 n witness m k old fresh donors seams fs vs s pre post l r w a B =
    7::df_frame n (witness ++ offer) m k old fresh donors seams vs s pre post l r w 0 B
Proof simp[df_serve_def]
QED

Theorem df_service_resume:
  action = 1 \/ action = 3 ==>
  df_serve action n witness m k old fresh donors seams fs vs s pre post l r w a B =
    df_run action n witness m k old fresh donors seams fs vs s pre post l r w a B
Proof
  Cases_on `df_run action n witness m k old fresh donors seams fs vs s pre post l r w a B` >>
  strip_tac >> gvs[df_serve_def]
QED
