Theory continuationFiniteFusion
Ancestors continuationShortestProbe conversionSpineFusion list rich_list option pair arithmetic

(* One pass checks both the displayed cut and every actual input. A halted
   implementation cannot match a live residual, including a retry frame. *)
Definition cff_succ_def:
  cff_succ rows NONE NONE = T /\
  cff_succ rows (SOME x) (SOME y) = MEM (x,y) rows /\
  cff_succ rows (SOME x) NONE = F /\ cff_succ rows NONE (SOME y) = F
End

Theorem cff_succ_law:
  cff_succ rows u v <=> OPTREL (λx y. MEM (x,y) rows) u v
Proof Cases_on `u` >> Cases_on `v` >> simp[cff_succ_def]
QED

Definition cff_check_def:
  cff_check alphabet cut step cut' step' rows (x,y) <=>
    cut x = cut' y /\ EVERY (λi.
      FST (step x i) = FST (step' y i) /\
      cff_succ rows (SND (step x i)) (SND (step' y i))) alphabet
End

Definition cff_iter_def:
  cff_iter check 0 rows = rows /\
  cff_iter check (SUC n) rows =
    let smaller = FILTER (check rows) rows in
      if smaller = rows then rows else cff_iter check n smaller
End

Triviality cff_filter_strict:
  !rows. FILTER test rows <> rows ==> LENGTH (FILTER test rows) < LENGTH rows
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `test h` >> simp[] >>
  metis_tac[LENGTH_FILTER_LEQ,LESS_EQ_IMP_LESS_SUC]
QED

Theorem cff_fixed:
  !n rows. LENGTH rows <= n ==>
    FILTER (check (cff_iter check n rows)) (cff_iter check n rows) = cff_iter check n rows
Proof
  Induct >- simp[cff_iter_def] >>
  rpt strip_tac >> simp[cff_iter_def,LET_THM] >>
  Cases_on `FILTER (check rows) rows = rows` >> simp[] >>
  first_x_assum irule >> drule cff_filter_strict >> decide_tac
QED

Definition cff_table_def:
  cff_table alphabet cut step cut' step' rows =
    cff_iter (cff_check alphabet cut step cut' step') (LENGTH rows) rows
End

(* Bounded filtering computes the greatest relation on the listed pairs
   whose observations and legal next steps agree. The program alphabet can
   be a finite subset of an infinite HOL input type. *)
Definition cff_closed_def:
  cff_closed alphabet step step' rows <=>
    !x y i u v. MEM (x,y) rows /\ MEM i alphabet /\ SND (step x i) = SOME u /\
      SND (step' y i) = SOME v ==> MEM (u,v) rows
End

Theorem cff_table_checks:
  let table = cff_table alphabet cut step cut' step' rows in
  !x y. MEM (x,y) table ==> cff_check alphabet cut step cut' step' table (x,y)
Proof
  simp[LET_THM] >>
  qabbrev_tac `check = cff_check alphabet cut step cut' step'` >>
  qabbrev_tac `table = cff_table alphabet cut step cut' step' rows` >>
  `FILTER (check table) table = table` by
     simp[Abbr `table`,Abbr `check`,cff_table_def,cff_fixed] >>
  metis_tac[MEM_FILTER]
QED

Triviality cff_finite_sound:
  (!x y. MEM (x,y) table ==> cff_check alpha cut step cut' step' table (x,y)) ==>
  !inputs x y. EVERY (λi. MEM i alpha) inputs /\ MEM (x,y) table ==>
    csf_trace cut step x inputs = csf_trace cut' step' y inputs
Proof
  strip_tac >> Induct >> rpt strip_tac >>
  `cff_check alpha cut step cut' step' table (x,y)` by metis_tac[] >>
  fs[cff_check_def,csf_trace_def,EVERY_MEM] >>
  first_x_assum (qspec_then `h` mp_tac) >>
  Cases_on `SND (step x h)` >> Cases_on `SND (step' y h)` >>
  simp[cff_succ_def] >> metis_tac[]
QED

Triviality cff_agree_next:
  csp_agree alpha cut step x cut' step' y ==>
  cut x = cut' y /\ !i. MEM i alpha ==> FST (step x i) = FST (step' y i) /\
    OPTREL (λu v. csp_agree alpha cut step u cut' step' v) (SND (step x i)) (SND (step' y i))
Proof
  simp[csp_agree_def] >> strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[csf_trace_def]) >>
  rpt strip_tac >> first_x_assum (fn h =>
    assume_tac (Q.SPEC `[i]` h) >>
    assume_tac (Q.GEN `w` (Q.SPEC `i::w` h))) >>
  Cases_on `SND (step x i)` >> Cases_on `SND (step' y i)` >> fs[csf_trace_def]
QED

Definition cff_keeps_def:
  cff_keeps a cut step cut' step' base rows <=>
    !x y. MEM (x,y) base /\ csp_agree a cut step x cut' step' y ==> MEM (x,y) rows
End

Triviality cff_pass_keeps:
  cff_closed alpha step step' base /\ cff_keeps alpha cut step cut' step' base rows ==>
  cff_keeps alpha cut step cut' step' base
    (FILTER (cff_check alpha cut step cut' step' rows) rows)
Proof
  simp[cff_keeps_def,MEM_FILTER] >> rpt strip_tac
  >- (drule cff_agree_next >> simp[cff_check_def,EVERY_MEM] >> strip_tac >>
      gen_tac >> strip_tac >> first_x_assum (qspec_then `i` mp_tac) >>
      Cases_on `SND (step x i)` >> Cases_on `SND (step' y i)` >>
      simp[cff_succ_def] >> fs[cff_closed_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem cff_table_complete:
  cff_closed alpha step step' base ==>
  cff_keeps alpha cut step cut' step' base (cff_table alpha cut step cut' step' base)
Proof
  strip_tac >>
  `!n rows. cff_keeps alpha cut step cut' step' base rows ==>
    cff_keeps alpha cut step cut' step' base
      (cff_iter (cff_check alpha cut step cut' step') n rows)` by
    (Induct >> simp[cff_iter_def,LET_THM] >> rw[] >> metis_tac[cff_pass_keeps]) >>
  simp[cff_table_def] >> first_x_assum irule >> simp[cff_keeps_def]
QED

Theorem cff_decides:
  cff_closed alpha step step' rows /\ MEM (s,t) rows ==>
  (MEM (s,t) (cff_table alpha cut step cut' step' rows) <=>
   csp_agree alpha cut step s cut' step' t)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> simp[csp_agree_def] >>
      metis_tac[MATCH_MP cff_finite_sound (SIMP_RULE bool_ss [LET_THM] cff_table_checks)]) >>
  metis_tac[cff_keeps_def,cff_table_complete]
QED

Theorem cff_full:
  (!i. MEM i alpha) /\ cff_closed alpha step step' rows /\ MEM (s,t) rows ==>
  (MEM (s,t) (cff_table alpha cut step cut' step' rows) <=>
   csf_equivalent cut step s cut' step' t)
Proof simp[cff_decides,csp_agree_def,csf_equivalent_def,EVERY_MEM]
QED

(* A checked finite presentation can stand in for each concrete resident.
   The concrete journal may grow without bound. Only the model residuals
   need to fit the finite pair table. *)
Theorem cff_presented:
  cff_closed alpha model model' rows /\ MEM (x,y) rows /\
  csp_agree alpha realcut realstep s cut model x /\
  csp_agree alpha realcut' realstep' t cut' model' y ==>
  (MEM (x,y) (cff_table alpha cut model cut' model' rows) <=>
   csp_agree alpha realcut realstep s realcut' realstep' t)
Proof strip_tac >> simp[cff_decides] >> fs[csp_agree_def] >> metis_tac[]
QED

(* Check closure from finite input before running an unbounded-length search.
   A missing pair in an invalid certificate is distinct from an equal pair.
   A live frame opposed to a halted frame is immediately distinguishable. *)
Definition cff_inside_def:
  cff_inside rows NONE right = T /\
  cff_inside rows (SOME u) NONE = T /\
  cff_inside rows (SOME u) (SOME v) = MEM (u,v) rows
End

Triviality cff_inside_exact:
  cff_inside rows s t <=> !u v. s = SOME u /\ t = SOME v ==> MEM (u,v) rows
Proof Cases_on `s` >> Cases_on `t` >> simp[cff_inside_def] >> metis_tac[]
QED

Definition cff_accept_def:
  cff_accept alpha step step' rows =
    EVERY (λ(x,y). EVERY (λi. cff_inside rows (SND (step x i)) (SND (step' y i))) alpha) rows
End

Theorem cff_accept_exact:
  cff_accept alpha step step' rows <=> cff_closed alpha step step' rows
Proof simp[cff_accept_def,cff_closed_def,EVERY_MEM,FORALL_PROD,cff_inside_exact] >> metis_tac[]
QED

Definition cff_probe_def:
  cff_probe alpha cut step s cut' step' t rows =
    if ~cff_accept alpha step step' rows \/ ~MEM (s,t) rows then NONE
    else let table = cff_table alpha cut step cut' step' rows in
      SOME (csp_probe alpha (λx y. MEM (x,y) table) cut step s cut' step' t)
End

Theorem cff_probe_reject:
  cff_probe alpha cut step s cut' step' t rows = NONE <=>
    ~cff_closed alpha step step' rows \/ ~MEM (s,t) rows
Proof simp[cff_probe_def,cff_accept_exact,AllCaseEqs()]
QED

Theorem cff_probe_equal:
  cff_closed alpha step step' rows /\ MEM (s,t) rows ==>
  (cff_probe alpha cut step s cut' step' t rows = SOME NONE <=>
   csp_agree alpha cut step s cut' step' t)
Proof
  strip_tac >> simp[cff_probe_def,cff_accept_exact,LET_THM] >>
  match_mp_tac csp_probe_relative_none >> simp[cff_decides]
QED

Theorem cff_probe_shortest:
  cff_closed alpha step step' rows /\ MEM (s,t) rows /\
  ~csp_agree alpha cut step s cut' step' t ==>
  ?p. cff_probe alpha cut step s cut' step' t rows = SOME (SOME p) /\
      EVERY (λi. MEM i alpha) p /\ csf_trace cut step s p <> csf_trace cut' step' t p /\
      (!q. EVERY (λi. MEM i alpha) q /\ LENGTH q < LENGTH p ==>
           csf_trace cut step s q = csf_trace cut' step' t q)
Proof
  strip_tac >> simp[cff_probe_def,cff_accept_exact,LET_THM] >>
  match_mp_tac csp_probe_relative_shortest >> simp[cff_decides]
QED

(* An equivariant readout is a finite presentation even when the concrete
   state stores a tape that grows on every input. Only admitted inputs and
   reachable concrete states have to commute with the decoder. *)
Theorem cff_projection:
  (!s. valid s ==> realcut s = cut (decode s)) /\
  (!s i. valid s /\ MEM i alpha ==>
     FST (realstep s i) = FST (step (decode s) i) /\
     OPTION_MAP decode (SND (realstep s i)) = SND (step (decode s) i) /\
     !t. SND (realstep s i) = SOME t ==> valid t) ==>
  !w s. valid s /\ EVERY (λi. MEM i alpha) w ==>
    csf_trace realcut realstep s w = csf_trace cut step (decode s) w
Proof
  strip_tac >> Induct >> simp[csf_trace_def] >> rpt strip_tac >>
  `OPTION_MAP decode (SND (realstep s h)) = SND (step (decode s) h)` by metis_tac[] >>
  Cases_on `SND (realstep s h)` >>
  Cases_on `SND (step (decode s) h)` >> gvs[] >> metis_tac[]
QED
