Theory coordinateReadoutService
Ancestors
  coordinateReadoutWords dependentCoordinateReadout residentChartWire
  residentChartCallWords residentChartTermWords conversionScriptRows
  dependentFrameWords dependentFrame list option pair sum

(* The observer travels beside the sealed image. This preserves the image
   bytes that the current cut's observation warrants actually name. *)
Definition dck_packet_def:
  dck_packet k obs fs image =
    csw_block (dc_pack_term k) ++ dc_return_packet obs fs image
End

Definition dck_call_def:
  dck_call k action image (scope:num) domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B =
    if action <> 1n then [2n] else
      case dck_read k image domain channels history obs fs
        n wit m sel old fresh ds ss vs s pre post l r w B of
        INL denied => denied | INR verdict => dck_result_words verdict
End

Definition dck_wire_def:
  dck_wire ws =
    case csw_get_block ws of NONE => [2n] | SOME (tape,call) =>
    case dc_parse_term tape of NONE => [2] | SOME k =>
      dc_wire_with (dck_call k) call
End
