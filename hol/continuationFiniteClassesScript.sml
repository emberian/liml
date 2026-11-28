Theory continuationFiniteClasses
Ancestors continuationFiniteFusion continuationShortestProbe continuationProbe
          continuationDiscriminator conversionSpineFusion alist list option pair

(* A command vocabulary can be a strict finite part of the input type.
   An out-of-vocabulary experiment has the same empty readout at every row. *)
Definition cfc_observe_def:
  cfc_observe alpha cut step frame r p =
    if EVERY (λi. MEM i alpha) p then SOME (csf_trace cut step (frame r) p)
    else NONE
End

Theorem cfc_observation:
  (!p. cfc_observe a cut step frame x p = cfc_observe a cut step frame y p) <=>
  csp_agree a cut step (frame x) cut step (frame y)
Proof simp[cfc_observe_def,csp_agree_def] >> metis_tac[SOME_11]
QED

Definition cfc_covered_def:
  cfc_covered rows chart frame pairs =
    EVERY (λ(x,y). chart x <> chart y \/ MEM (frame x,frame y) pairs) (cdp_pairs rows rows)
End

Theorem cfc_covered_exact:
  cfc_covered rows chart frame pairs <=>
  !x y. MEM x rows /\ MEM y rows /\ chart x = chart y ==> MEM (frame x,frame y) pairs
Proof simp[cfc_covered_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Definition cfc_separator_def:
  cfc_separator a cut step frame table x y =
    csp_probe a (λs t. MEM (s,t) table) cut step (frame x) cut step (frame y)
End

Triviality cfc_separates:
  cff_closed a step step pairs /\ cfc_covered rows chart frame pairs ==>
  let table = cff_table a cut step cut step pairs in
  !x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\
        (?p. cfc_observe a cut step frame x p <> cfc_observe a cut step frame y p) ==>
        ?p. cfc_separator a cut step frame table x y = SOME p /\
            cfc_observe a cut step frame x p <> cfc_observe a cut step frame y p
Proof
  simp[LET_THM] >> rpt strip_tac >>
  `MEM (frame x,frame y) pairs` by metis_tac[cfc_covered_exact] >>
  `~csp_agree a cut step (frame x) cut step (frame y)` by metis_tac[cfc_observation] >>
  drule_all cff_probe_shortest >> simp[cff_probe_def,cff_accept_exact,LET_THM] >>
  strip_tac >> qexists_tac `p'` >> simp[cfc_observe_def,cfc_separator_def]
QED

(* The decision table is computed once before pairwise witness generation.
   IDs are local to their chart address and to this returned dictionary. *)
Definition cfc_emit_def:
  cfc_emit rows chart observe probes =
    MAP (λr. (r,chart r,cdi_label rows chart (cdp_signature probes observe) r)) rows
End

Definition cfc_compile_def:
  cfc_compile alpha cut step rows chart frame pairs =
    if cff_accept alpha step step pairs /\ cfc_covered rows chart frame pairs then
      let table = cff_table alpha cut step cut step pairs in
      let probes = cdp_basis rows chart (cfc_separator alpha cut step frame table) in
        SOME (probes,cfc_emit rows chart (cfc_observe alpha cut step frame) probes)
    else NONE
End

Theorem cfc_rejected:
  cfc_compile a cut step rows chart frame pairs = NONE <=>
  ~cff_closed a step step pairs \/
  ?x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\ ~MEM (frame x,frame y) pairs
Proof simp[cfc_compile_def,cff_accept_exact,cfc_covered_exact,LET_THM] >> metis_tac[]
QED

Theorem cfc_probe_count:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) ==>
  LENGTH probes <= LENGTH rows * LENGTH rows
Proof rw[cfc_compile_def,LET_THM] >> gvs[] >> pure_rewrite_tac[arithmeticTheory.EXP_2] >> MATCH_ACCEPT_TAC cdp_basis_bound
QED

Triviality cfc_lookup:
  !rows r f. MEM r rows ==> ALOOKUP (MAP (λx. (x,f x)) rows) r = SOME (f r)
Proof Induct >> simp[] >> rpt gen_tac >> strip_tac >> gvs[]
QED

Triviality cfc_emit_read:
  MEM r rows ==>
  ALOOKUP (cfc_emit rows chart observe probes) r =
    SOME (chart r,cdi_label rows chart (cdp_signature probes observe) r)
Proof
  qspecl_then [`rows`,`r`,`λx. (chart x,cdi_label rows chart (cdp_signature probes observe) x)`]
    mp_tac cfc_lookup >> simp[cfc_emit_def]
QED

Theorem cfc_read:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) ==>
  !x. MEM x rows ==> ALOOKUP labels x =
    SOME (chart x,cdi_label rows chart (cdp_signature probes (cfc_observe a cut step frame)) x)
Proof rw[cfc_compile_def,LET_THM] >> gvs[cfc_emit_read]
QED

Triviality cfc_codes:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) ==>
  let sigof = cdp_signature probes (cfc_observe a cut step frame) in
  !x y. MEM x rows /\ MEM y rows ==>
    ((chart x,cdi_label rows chart sigof x) = (chart y,cdi_label rows chart sigof y) <=>
     chart x = chart y /\ csp_agree a cut step (frame x) cut step (frame y))
Proof
  rw[cfc_compile_def,LET_THM] >> gvs[cff_accept_exact] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM,cfc_observation]
    (DISCH_ALL (MATCH_MP cdp_basis_labels (UNDISCH (SIMP_RULE bool_ss [LET_THM] cfc_separates))))]
QED

Theorem cfc_partition:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) /\
  MEM x rows /\ MEM y rows ==>
  (ALOOKUP labels x = ALOOKUP labels y <=>
   chart x = chart y /\ csp_agree a cut step (frame x) cut step (frame y))
Proof
  strip_tac >> drule cfc_read >>
  disch_then (fn th => assume_tac (Q.SPEC `x` th) >> assume_tac (Q.SPEC `y` th)) >>
  drule cfc_codes >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  disch_then (qspecl_then [`x`,`y`] mp_tac) >> simp[]
QED

(* The codebook size at an address is exactly the number of distinct legal
   futures reachable there. Any numeric key preserving all those futures
   needs that many slots; the emitted dictionary attains the bound. *)
Theorem cfc_fits:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) ==>
  ((?key. (!x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\ key x = key y ==>
                  csp_agree a cut step (frame x) cut step (frame y)) /\
          !x. MEM x rows /\ chart x = here ==> key x < n) <=>
   LENGTH (cdi_values rows chart (cdp_signature probes (cfc_observe a cut step frame)) here) <= n)
Proof
  strip_tac >> drule cfc_codes >> simp[LET_THM] >> strip_tac >>
  qabbrev_tac `sigof = cdp_signature probes (cfc_observe a cut step frame)` >>
  `!x y. MEM x rows /\ MEM y rows /\ chart x = chart y ==>
         (sigof x = sigof y <=> csp_agree a cut step (frame x) cut step (frame y))`
    by metis_tac[cdi_refined_exact,PAIR_EQ] >>
  simp[GSYM cdi_fits,cdi_adequate_def] >> metis_tac[]
QED

Triviality cfc_dense:
  (?r. MEM r rows /\ chart r = here /\ cdi_label rows chart sigof r = i) <=>
  i < LENGTH (cdi_values rows chart sigof here)
Proof
  `MEM i (cdi_values rows chart (cdi_label rows chart sigof) here) <=>
   i < LENGTH (cdi_values rows chart sigof here)`
    by simp[cdi_exact_range] >>
  metis_tac[cdi_member]
QED

Theorem cfc_slots:
  cfc_compile a cut step rows chart frame pairs = SOME (probes,labels) ==>
  ((?r. MEM r rows /\ ALOOKUP labels r = SOME (here,i)) <=>
   i < LENGTH (cdi_values rows chart (cdp_signature probes (cfc_observe a cut step frame)) here))
Proof
  strip_tac >> drule cfc_read >> strip_tac >>
  qabbrev_tac `sigof = cdp_signature probes (cfc_observe a cut step frame)` >>
  `!r. MEM r rows ==> (ALOOKUP labels r = SOME (here,i) <=>
                       chart r = here /\ cdi_label rows chart sigof r = i)` by simp[] >>
  metis_tac[cfc_dense]
QED
