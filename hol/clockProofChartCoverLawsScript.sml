Theory clockProofChartCoverLaws
Ancestors clockProofChartCover clockProofChartSparseSearch clockProofChartSparseLaws clockProofChartSparse
          clockProofChartSparseScanLaws clockProofChartSparseScan clockProofChartWireLaws
          clockProofChartWire clockProofChartLaws clockProofChart clockProofDegree circleTransport
          circleTransportClaim integer arithmetic list

Theorem cpv_mul_value:
  ct_value (cpv_mul d k) = ct_value d * ct_value k
Proof
  Cases_on `d` >> Cases_on `k` >>
  simp[cpv_mul_def,ct_value_def,ct_neg_value,INT_MUL_LNEG,INT_MUL_RNEG,INT_NEG_MUL2,INT_MUL]
QED

Triviality cpv_pos_source:
  !n. ?p. cpt_degree p = CPos n
Proof
  Induct >- (qexists_tac `CPTStay` >> simp[cpt_degree_def]) >>
  pop_assum strip_assume_tac >> qexists_tac `CPTThen CPTIncoming p` >>
  simp[cpt_degree_def,ct_add_def,ADD1]
QED

Theorem cpv_degree_onto:
  !d. ?p. cpt_degree p = d
Proof
  Cases >- simp[cpv_pos_source] >>
  qspec_then `SUC n` strip_assume_tac cpv_pos_source >>
  qexists_tac `CPTReverse p` >> simp[cpt_degree_def,ct_neg_def]
QED

Theorem cpv_mul_program:
  cpt_apply p k = cpv_mul (cpt_degree p) k
Proof metis_tac[ct_value_injective,cpv_mul_value,cpt_scale]
QED

Triviality cpv_zero[simp]:
  cpv_mul (CPos 0) k = CPos 0
Proof simp[GSYM ct_value_injective,cpv_mul_value,ct_value_def]
QED

Triviality cpv_empty_scan[simp]:
  !ns. cps_scan (λn:num. F) ns = 0
Proof Induct >> simp[cps_scan_def]
QED

Theorem cpv_virtual_points:
  cps_points (CPCCompose (CPCLinear p) c) ++ cps_points (CPCCompose c (CPCLinear p)) =
  cpv_points c (cpt_degree p)
Proof
  Cases_on `cps_support c` >>
  simp[cps_points_def,cps_support_def,cps_join_def,cps_preimages_def,cpv_points_def] >>
  rpt IF_CASES_TAC >> simp[]
QED

Theorem cpv_virtual_first:
  cps_first (CPCCompose (CPCLinear p) c) (CPCCompose c (CPCLinear p)) =
  cpv_first c (cpt_degree p)
Proof
  simp[cps_first_def,cpv_first_def,cpv_virtual_points,cpc_apply_def,cpv_mul_program] >>
  Cases_on `cpt_degree p = CPos 0` >> simp[cpc_pointed]
QED

(* Erasing the result tag exhibits the wire computation as the same
   sparse comparison at every signed input. The existential program used
   in the proof never gets serialized or evaluated by the worker. *)
Theorem cpv_sparse_results:
  cpv_check c (cpt_degree p) = 7::reply <=>
  cps_check (CPCCompose (CPCLinear p) c) (CPCCompose c (CPCLinear p)) = 6::reply
Proof
  simp[cpv_check_def,cps_check_def,cpv_virtual_first,cpc_apply_def,cpv_mul_program] >>
  Cases_on `cpv_first c (cpt_degree p) = 0` >> simp[]
QED

Theorem cpv_packet:
  cpv_execute (6::cpc_put c d) = cpv_check c d
Proof simp[cpv_execute_def]
QED

Theorem cpv_sparse_work:
  LENGTH (cps_candidates (cpv_points c d)) <= 2 + 6 * cps_guards c
Proof
  mp_tac (Q.SPEC `c` cps_support_size) >>
  simp[cps_candidates_work,cpv_points_def,cps_preimages_def] >>
  IF_CASES_TAC >> simp[] >> decide_tac
QED
