Theory clockProofChartSparseResults
Ancestors clockProofChartSparseSearch clockProofChartSparseScanLaws clockProofChartSparseLaws
          clockProofChartSparseScan clockProofChartSparse clockProofChartWindow clockProofChart
          clockProofDegree circleTransport list arithmetic

Theorem cps_chart_local:
  cps_local (cps_points a ++ cps_points b)
    (λn. cpc_apply a (CPos n) <> cpc_apply b (CPos n))
Proof
  qspec_then `a` (qx_choosel_then [`d`,`u`] strip_assume_tac) cps_affine >>
  qspec_then `b` (qx_choosel_then [`h`,`v`] strip_assume_tac) cps_affine >>
  mp_tac (Q.INST
    [`f` |-> `λn. ct_value (cpc_apply a (CPos n))`,
     `g` |-> `λn. ct_value (cpc_apply b (CPos n))`,
     `E` |-> `cps_points a ++ cps_points b`, `b` |-> `u:int`]
    cps_affine_local) >>
  simp[ct_value_injective] >> disch_then irule >> simp[MEM_APPEND]
QED

Theorem cps_first_lower:
  0 < n /\ cpc_apply a (CPos n) <> cpc_apply b (CPos n) ==>
    0 < cps_first a b /\ cps_first a b <= n
Proof
  mp_tac (MATCH_MP (ONCE_REWRITE_RULE[GSYM AND_IMP_INTRO] cps_sparse_least)
                   (Q.INST [`a` |-> `a`,`b` |-> `b`] cps_chart_local)) >>
  simp[cps_first_def]
QED

Theorem cps_first_witness:
  cps_first a b <> 0 ==>
    cpc_apply a (CPos (cps_first a b)) <> cpc_apply b (CPos (cps_first a b))
Proof simp[cps_first_def] >> metis_tac[cps_scan_witness]
QED

Theorem cps_same_exact:
  cps_check a b = [6;1] <=> !k. cpc_apply a k = cpc_apply b k
Proof
  simp[cps_check_def,cpe_positive_ext] >>
  Cases_on `cps_first a b = 0` >> simp[] >>
  metis_tac[cps_first_lower,cps_first_witness,prim_recTheory.LESS_REFL,NOT_ZERO_LT_ZERO]
QED

Theorem cps_least_exact:
  cps_check a b = [6;0;n;cpt_zig x;cpt_zig y] <=>
    0<n /\ x=cpc_apply a (CPos n) /\ y=cpc_apply b (CPos n) /\ x<>y /\
    !j. 0<j /\ j<n ==> cpc_apply a (CPos j)=cpc_apply b (CPos j)
Proof
  Cases_on `cps_first a b = 0` >> simp[cps_check_def] >>
  `!z w. cpt_zig z = cpt_zig w <=> z=w` by metis_tac[cpt_unzig_zig] >>
  asm_simp_tac bool_ss [] >>
  metis_tac[cps_first_lower,cps_first_witness,NOT_ZERO_LT_ZERO,NOT_LESS,LESS_EQUAL_ANTISYM,prim_recTheory.LESS_REFL]
QED

Theorem cps_check_cover:
  cps_check a b = [6;1] \/
  ?n x y. cps_check a b = [6;0;n;cpt_zig x;cpt_zig y]
Proof Cases_on `cps_first a b = 0` >> simp[cps_check_def] >> metis_tac[]
QED
