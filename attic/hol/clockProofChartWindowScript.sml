Theory clockProofChartWindow
Ancestors clockProofChartEquality clockProofChartLaws clockProofChart clockProofDegree
          circleTransport integer arithmetic
Libs Cooper

Theorem cpe_two_points:
  (a*x + b = c*x + d:int) /\ a*(x+1) + b = c*(x+1) + d ==>
  !y. a*y + b = c*y + d
Proof
  simp[INT_LDISTRIB] >> rpt strip_tac >>
  `a = c` by Cooper.COOPER_TAC >> gvs[]
QED

Theorem cpe_affine_window:
  (!n. cut < n ==> f n = a * &n + b) /\
  (!n. cut < n ==> g n = c * &n + d) /\
  (!n. 0 < n /\ n <= cut + 2 ==> f n = g n) ==>
  !n. 0 < n ==> (f n = g n:int)
Proof
  strip_tac >>
  `f (cut+1) = g (cut+1) /\ f (cut+2) = g (cut+2)` by simp[] >>
  `cut < cut+1 /\ cut < cut+2` by simp[] >>
  `a * &(cut+1) + b = c * &(cut+1) + d /\
   a * &(cut+2) + b = c * &(cut+2) + d` by metis_tac[] >>
  `&(cut+2) = &(cut+1) + 1:int` by simp[INT_ADD] >>
  `!y. a*y+b = c*y+d` by metis_tac[cpe_two_points] >>
  rpt strip_tac >> Cases_on `cut<n` >> simp[] >>
  first_x_assum irule >> decide_tac
QED

Theorem cpe_positive_ext:
  (!k. cpc_apply a k = cpc_apply b k) <=>
  !n. 0 < n ==> cpc_apply a (CPos n) = cpc_apply b (CPos n)
Proof
  eq_tac >> strip_tac >> simp[] >> Cases
  >- (Cases_on `n` >> simp[cpc_pointed]) >>
  metis_tac[cpc_odd,ct_neg_def,prim_recTheory.LESS_0]
QED

Theorem cpe_search_none:
  !fuel start. cpe_search a b fuel start = NONE <=>
   !n. start <= n /\ n < start + fuel ==> cpc_apply a (CPos n) = cpc_apply b (CPos n)
Proof
  Induct >> simp[cpe_search_def] >> gen_tac >>
  Cases_on `cpc_apply a (CPos start) = cpc_apply b (CPos start)` >> simp[]
  >- (eq_tac >> rpt strip_tac >> Cases_on `n=start` >> simp[] >>
      first_x_assum irule >> decide_tac) >>
  qexists_tac `start` >> simp[]
QED

Theorem cpe_search_some:
  !fuel start. (cpe_search a b fuel start = SOME (n,x,y)) <=>
    start <= n /\ n < start + fuel /\ x = cpc_apply a (CPos n) /\
    y = cpc_apply b (CPos n) /\ x <> y /\
    (!j. start <= j /\ j < n ==> cpc_apply a (CPos j) = cpc_apply b (CPos j))
Proof
  Induct >- (gen_tac >> Cases_on `start <= n` >> simp[cpe_search_def,DECIDE ``i <= (j:num) ==> ~(j<i)``]) >>
  gen_tac >> Cases_on `cpc_apply a (CPos start) = cpc_apply b (CPos start)` >> simp[cpe_search_def]
  >- (simp[ADD_CLAUSES] >> metis_tac[DECIDE ``!s n:num. s <= n <=> s = n \/ SUC s <= n``]) >>
  eq_tac >> strip_tac >> gvs[] >> TRY decide_tac >>
  metis_tac[DECIDE ``!s n:num. s<=n ==> s=n \/ s<n``,LESS_EQ_REFL,DECIDE ``!s j:num. s<=j ==> ~(j<s)``]
QED
