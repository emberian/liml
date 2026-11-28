Theory clockProofChartSparseSearch
Ancestors clockProofChartSparseScan clockProofChartSparse clockProofChartWire clockProofChart clockProofDegree

Definition cps_first_def:
  cps_first a b =
    cps_scan (λn. cpc_apply a (CPos n) <> cpc_apply b (CPos n))
      (cps_candidates (cps_points a ++ cps_points b))
End

Definition cps_check_def:
  cps_check a b =
    let n = cps_first a b in
      if n = 0 then [6n;1] else
      [6;0;n;cpt_zig (cpc_apply a (CPos n));cpt_zig (cpc_apply b (CPos n))]
End

Definition cps_execute_def:
  cps_execute [] = cpc_execute [] /\ cps_execute (opn::args) =
    if opn = 5 then
      (case cpc_prefix cpc_read args of NONE => [0] | SOME (a,more) =>
         case cpc_prefix cpc_read more of SOME (b,[]) => cps_check a b | _ => [0])
    else cpc_execute (opn::args)
End
