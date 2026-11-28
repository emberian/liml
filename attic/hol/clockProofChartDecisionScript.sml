Theory clockProofChartDecision
Ancestors clockProofChartWindow clockProofChartEquality clockProofChartWireLaws clockProofChartWire
          clockProofChart clockProofDegree circleTransport integer arithmetic list

Theorem cpe_check_cover:
  cpe_check a b = [6;1] \/ ?n x y. cpe_check a b = [6;0;n;cpt_zig x;cpt_zig y]
Proof
  simp[cpe_check_def] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED

Theorem cpe_check_yes:
  cpe_check a b = [6;1] <=>
  !n. 0<n /\ n <= MAX (cpe_cut a) (cpe_cut b) + 2 ==>
      cpc_apply a (CPos n) = cpc_apply b (CPos n)
Proof
  simp[cpe_check_def,CaseEq "option",CaseEq "prod",cpe_search_none] >>
  eq_tac >> rpt strip_tac >> first_x_assum irule >> decide_tac
QED

Theorem cpe_check_no:
  (cpe_check a b = [6;0;n;cpt_zig x;cpt_zig y]) <=>
  (0 < n /\ n <= MAX (cpe_cut a) (cpe_cut b) + 2 /\ x = cpc_apply a (CPos n) /\
   y = cpc_apply b (CPos n) /\ x <> y /\
   (!j. 0<j /\ j<n ==> cpc_apply a (CPos j) = cpc_apply b (CPos j)))
Proof
  `!j k. cpt_zig j = cpt_zig k <=> j=k` by metis_tac[cpt_unzig_zig] >>
  simp[cpe_check_def,CaseEq "option",CaseEq "prod",cpe_search_some,
       DECIDE ``!n:num. 1<=n <=> 0<n``,
       DECIDE ``!n bound:num. n<bound+3 <=> n<=bound+2``,
       DECIDE ``!n bound:num. n<1+(bound+2) <=> n<=bound+2``] >>
  metis_tac[]
QED

Theorem cpe_bounded_affine:
  (?a b:int. !n. cut < n ==> f n = a * &n + b) /\
  (?c d:int. !n. cut < n ==> g n = c * &n + d) ==>
  ((!n. 0<n /\ n<=cut+2 ==> f n = g n) <=> !n. 0<n ==> f n = g n)
Proof metis_tac[cpe_affine_window]
QED
