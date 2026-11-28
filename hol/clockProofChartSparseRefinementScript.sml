Theory clockProofChartSparseRefinement
Ancestors clockProofChartSparseResults clockProofChartSparseSearch clockProofChartEqualityLaws
          clockProofChartDecision clockProofChartEquality clockProofChartWire

Theorem cps_check_dense:
  cps_check a b = cpe_check a b
Proof
  metis_tac[cpe_check_cover,cpe_same_exact,cpe_least_exact,cps_same_exact,cps_least_exact]
QED

(* Covers every word packet, including malformed and truncated bodies
   as well as all earlier operation tags. *)
Theorem cps_execute_dense:
  cps_execute ws = cpe_execute ws
Proof Cases_on `ws` >> simp[cps_execute_def,cpe_execute_def,cps_check_dense]
QED
