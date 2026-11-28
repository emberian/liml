Theory clockProofChartCover
Ancestors clockProofChartSparseSearch clockProofChartSparseScan clockProofChartSparse
          clockProofChartWire clockProofChart clockProofDegree circleTransportClaim circleTransport

(* A cover's signed degree is a single transported integer. *)
Definition cpv_mul_def:
  cpv_mul (CPos a) (CPos b) = CPos (a*b) /\
  cpv_mul (CPos a) (CNeg b) = ct_neg (CPos (a*SUC b)) /\
  cpv_mul (CNeg a) (CPos b) = ct_neg (CPos (SUC a*b)) /\
  cpv_mul (CNeg a) (CNeg b) = CPos (SUC a*SUC b)
End

Definition cpv_points_def:
  cpv_points c d =
    let xs = cps_points c in
      cps_preimages (ct_magnitude d) xs ++ xs
End

Definition cpv_first_def:
  cpv_first c d =
    if d = CPos 0 then 0 else
    cps_scan (λn. cpc_apply c (cpv_mul d (CPos n)) <> cpv_mul d (cpc_apply c (CPos n)))
      (cps_candidates (cpv_points c d))
End

Definition cpv_check_def:
  cpv_check c d =
    let n = cpv_first c d in if n = 0 then [7n;1] else
      [7;0;n;cpt_zig (cpc_apply c (cpv_mul d (CPos n)));
             cpt_zig (cpv_mul d (cpc_apply c (CPos n)))]
End

Definition cpv_execute_def:
  cpv_execute [] = cps_execute [] /\
  cpv_execute (opn::args) =
    if opn = 6 then
      (case cpc_frame args of SOME ((c,d),[]) => cpv_check c d | _ => [0])
    else cps_execute (opn::args)
End
