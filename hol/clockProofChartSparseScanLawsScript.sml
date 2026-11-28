Theory clockProofChartSparseScanLaws
Ancestors clockProofChartSparseScan arithmetic list integer
Libs Cooper

Theorem cps_candidates_work:
  LENGTH (cps_candidates ns) = 2 + 3 * LENGTH ns
Proof
  simp[cps_candidates_def] >>
  Induct_on `ns` >> simp[cps_offsets_def,ADD1]
QED

Theorem cps_offsets_mem:
  !ns n. MEM n (cps_offsets ns) <=>
     ?k. MEM k ns /\ (n = k \/ n = SUC k \/ n = SUC (SUC k))
Proof
  Induct >> simp[cps_offsets_def] >> metis_tac[]
QED

Theorem cps_scan_witness:
  !xs. cps_scan P xs <> 0 ==> MEM (cps_scan P xs) xs /\ P (cps_scan P xs)
Proof
  Induct >> simp[cps_scan_def] >> gen_tac >> IF_CASES_TAC >> fs[]
QED

Theorem cps_scan_lower:
  !xs n. MEM n xs /\ 0 < n /\ P n ==>
    0 < cps_scan P xs /\ cps_scan P xs <= n
Proof
  Induct >> simp[cps_scan_def] >> rpt gen_tac >>
  IF_CASES_TAC >> fs[] >> rpt strip_tac >> gvs[] >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >> decide_tac
QED

Definition cps_local_def:
  cps_local E P <=>
    !k. 0 < k /\ ~MEM k E /\ ~MEM (SUC k) E /\ ~MEM (SUC (SUC k)) E /\
        ~P k /\ ~P (SUC k) ==> ~P (SUC (SUC k))
End

Theorem cps_least_covered:
  cps_local E P /\ 0 < n /\ P n /\ (!k. 0 < k /\ k < n ==> ~P k) ==>
    MEM n (cps_candidates E)
Proof
  simp[cps_candidates_def,cps_offsets_mem,cps_local_def] >> strip_tac >>
  Cases_on `n` >> gvs[] >>
  Cases_on `n'` >> gvs[] >>
  Cases_on `n` >> gvs[] >>
  `~P (SUC n') /\ ~P (SUC (SUC n'))` by
    (conj_tac >> first_x_assum irule >> decide_tac) >>
  qpat_x_assum `!k. _ ==> ~P (SUC (SUC k))` (qspec_then `SUC n'` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem cps_sparse_least:
  cps_local E P /\ 0 < k /\ P k ==>
  0 < cps_scan P (cps_candidates E) /\ cps_scan P (cps_candidates E) <= k
Proof
  strip_tac >>
  `?n. (0 < n /\ P n) /\ !m. m<n ==> ~(0 < m /\ P m)` by
    (irule (BETA_RULE (Q.SPEC `λn. 0 < n /\ P n` WOP)) >> metis_tac[]) >>
  `n <= k` by metis_tac[NOT_LESS] >>
  `MEM n (cps_candidates E)` by metis_tac[cps_least_covered] >>
  metis_tac[cps_scan_lower,LESS_EQ_TRANS]
QED

(* The recurrence is used only away from the exceptional support. *)
Theorem cps_affine_local:
  (!n. 0 < n /\ ~MEM n E ==> f n = d * &n + b) /\
  (!n. 0 < n /\ ~MEM n E ==> g n = h * &n + v) ==>
  cps_local E (λn. (f n:int) <> g n)
Proof
  simp[cps_local_def] >> rpt strip_tac >>
  `d * &n + b = h * &n + v /\ d * &SUC n + b = h * &SUC n + v` by
    (simp[] >> metis_tac[prim_recTheory.LESS_0]) >>
  fs[ADD1,GSYM INT_ADD,INT_LDISTRIB] >> Cooper.COOPER_TAC
QED
