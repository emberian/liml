Theory clockProofChartSparseLaws
Ancestors clockProofChartSparse clockProofChartLaws clockProofChart clockProofDegree
          circleTransport circleTransportClaim integer arithmetic list
Libs Cooper

Definition cps_orient_def:
  cps_orient revp k = if revp then ct_neg k else k
End

Theorem cps_apply_orient:
  cpc_apply g (cps_orient revp k) = cps_orient revp (cpc_apply g k)
Proof Cases_on `revp` >> simp[cps_orient_def,cpc_odd]
QED

Theorem cps_orient_compose:
  cps_orient f (cps_orient g k) = cps_orient (f <> g) k
Proof Cases_on `f` >> Cases_on `g` >> simp[cps_orient_def,ct_add_group]
QED

(* A constant's actual signed value is recovered by executing the chart.
   A nonzero slope keeps its orientation and scales positive magnitude. *)
Definition cps_regular_def:
  cps_regular c (s,xs) <=>
    if s = 0 then
      ?z. !n. 0 < n /\ ~MEM n xs ==> cpc_apply c (CPos n) = z
    else
      ?revp. !n. 0 < n /\ ~MEM n xs ==>
        cpc_apply c (CPos n) = cps_orient revp (CPos (s*n))
End

Theorem cps_preimage_sound:
  0 < s /\ MEM (s*n) xs ==> MEM n (cps_preimages s xs)
Proof
  rw[cps_preimages_def,MEM_MAP] >> qexists_tac `s*n` >>
  metis_tac[MULT_COMM,MULT_DIV]
QED

Theorem cps_linear_shape:
  cps_regular (CPCLinear p) (ct_magnitude (cpt_degree p),[])
Proof
  Cases_on `cpt_degree p` >> simp[cps_regular_def,ct_magnitude_def,cpc_apply_def]
  >- (Cases_on `n = 0` >> simp[] >-
       (qexists_tac `CPos 0` >> simp[GSYM ct_value_injective,cpt_scale,ct_value_def]) >>
      qexists_tac `F` >> simp[cps_orient_def,GSYM ct_value_injective,cpt_scale,ct_value_def,INT_MUL]) >>
  qexists_tac `T` >> simp[cps_orient_def,GSYM ct_value_injective,cpt_scale,ct_neg_value,
                          ct_value_def,GSYM INT_NEG_LMUL,INT_MUL]
QED

Theorem cps_branch_shape:
  cps_regular no (s,xs) ==> cps_regular (CPCAt m yes no) (s,m::xs)
Proof
  Cases_on `s = 0` >> simp[cps_regular_def,cpc_apply_def,ct_magnitude_def] >>
  metis_tac[]
QED

Theorem cps_composition_shape:
  cps_regular f (s,xs) /\ cps_regular g (t,ys) ==>
  cps_regular (CPCCompose f g) (cps_join (s,xs) (t,ys))
Proof
  Cases_on `s = 0` >-
    (simp[cps_regular_def,cps_join_def,cps_preimages_def,cpc_apply_def] >>
     metis_tac[]) >>
  Cases_on `t = 0` >> simp[cps_regular_def,cps_join_def,cpc_apply_def] >>
  rpt strip_tac
  >- (qexists_tac `cps_orient revp z` >> rpt strip_tac >>
      `~MEM (n*s) ys` by metis_tac[cps_preimage_sound,NOT_ZERO_LT_ZERO,MULT_COMM] >>
      simp[cps_apply_orient]) >>
  qexists_tac `revp <> revp'` >> rpt strip_tac >>
  `~MEM (n*s) ys` by metis_tac[cps_preimage_sound,NOT_ZERO_LT_ZERO,MULT_COMM] >>
  simp[cps_apply_orient,cps_orient_compose]
QED

Theorem cps_support_regular:
  !c. cps_regular c (cps_support c)
Proof
  Induct >> simp[cps_support_def,cps_linear_shape]
  >- (simp[cps_regular_def,cpc_apply_def,cpc_set_def] >> metis_tac[NOT_ZERO_LT_ZERO])
  >- (Cases_on `cps_support c'` >> gvs[] >> metis_tac[cps_branch_shape]) >>
  Cases_on `cps_support c` >> Cases_on `cps_support c'` >> gvs[] >>
  metis_tac[cps_composition_shape]
QED

Theorem cps_affine:
  !c. ?d b:int. !n. 0<n /\ ~MEM n (cps_points c) ==>
    ct_value (cpc_apply c (CPos n)) = d * &n + b
Proof
  gen_tac >> mp_tac (Q.SPEC `c` cps_support_regular) >>
  Cases_on `cps_support c` >> Cases_on `q = 0` >> simp[cps_regular_def,cps_points_def] >>
  strip_tac
  >- (qexistsl_tac [`0:int`,`ct_value z`] >> simp[]) >>
  Cases_on `revp` >> gvs[cps_orient_def]
  >- (qexistsl_tac [`-&q:int`,`0:int`] >> simp[ct_neg_value,ct_value_def,INT_MUL,GSYM INT_NEG_LMUL]) >>
  qexistsl_tac [`&q:int`,`0:int`] >> simp[ct_value_def,INT_MUL]
QED

(* The number of exceptional probes depends only on the written syntax.
   In particular a large literal radius consumes a single list cell. *)
Definition cps_guards_def:
  cps_guards (CPCLinear _) = 0 /\ cps_guards (CPCSet _) = 0 /\
  cps_guards (CPCAt _ yes no) = SUC (cps_guards no) /\
  cps_guards (CPCCompose f g) = cps_guards f + cps_guards g
End

Theorem cps_support_size:
  !c. LENGTH (cps_points c) <= cps_guards c
Proof
  Induct >> simp[cps_guards_def,cps_support_def,cps_points_def]
  >- (Cases_on `cps_support c'` >> gvs[cps_points_def]) >>
  Cases_on `cps_support c` >> Cases_on `cps_support c'` >>
  gvs[cps_points_def,cps_join_def,cps_preimages_def] >>
  rw[] >> simp[] >> decide_tac
QED
