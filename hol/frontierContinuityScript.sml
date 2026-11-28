Theory frontierContinuity
Ancestors
  frontierReplay arithmetic list option pair pred_set sum

(* A cut contains the evidence it can actually deliver. Extending it may
   retain a proved negative answer; the value NONE of the database itself
   represents an unresolved demand. Directed families may use arbitrary
   indexing and need not be countable chains. *)
Definition afc_le_def:
  afc_le d e <=> !q a. d q = SOME a ==> e q = SOME a
End

Definition afc_directed_def:
  afc_directed C <=> (?d. C d) /\
    !d e. C d /\ C e ==> ?f. C f /\ afc_le d f /\ afc_le e f
End

Definition afc_value_def:
  afc_value C q a <=> ?d. C d /\ d q = SOME a
End

Definition afc_union_def:
  afc_union C q = if ?a. afc_value C q a then
    SOME (@a. afc_value C q a) else NONE
End

Theorem afc_le_trans:
  afc_le d e /\ afc_le e f ==> afc_le d f
Proof
  simp[afc_le_def] >> metis_tac[]
QED

Theorem afc_compatible:
  afc_directed C /\ afc_value C q a /\ afc_value C q b ==> a = b
Proof
  strip_tac >>
  `?d. C d /\ d q = SOME a` by metis_tac[afc_value_def] >>
  `?e. C e /\ e q = SOME b` by metis_tac[afc_value_def] >>
  `?f. C f /\ afc_le d f /\ afc_le e f` by metis_tac[afc_directed_def] >>
  `f q = SOME a` by metis_tac[afc_le_def] >>
  `f q = SOME b` by metis_tac[afc_le_def] >> gvs[]
QED

Theorem afc_union_value:
  afc_directed C ==> (afc_union C q = SOME a <=> afc_value C q a)
Proof
  rw[afc_union_def] >> metis_tac[SELECT_AX,afc_compatible]
QED

Theorem afc_upper:
  afc_directed C /\ C d ==> afc_le d (afc_union C)
Proof
  simp[afc_le_def,afc_union_value,afc_value_def] >> metis_tac[afc_union_value,afc_value_def]
QED

Theorem afc_lub:
  afc_directed C ==> (afc_le (afc_union C) d <=> !e. C e ==> afc_le e d)
Proof
  strip_tac >> simp[afc_le_def,afc_union_value,afc_value_def] >> metis_tac[]
QED

Definition afc_domain_def:
  afc_domain d = {q | ?a. d q = SOME a}
End

Definition afc_restrict_def:
  afc_restrict d s q = if q IN s then d q else NONE
End

Definition afc_basis_def:
  afc_basis d e <=> ?s. FINITE s /\ e = afc_restrict d s
End

Theorem afc_restrict_le:
  afc_le (afc_restrict d s) d
Proof
  rw[afc_le_def,afc_restrict_def] >> metis_tac[]
QED

Theorem afc_restrict_mono:
  s SUBSET t ==> afc_le (afc_restrict d s) (afc_restrict d t)
Proof
  rw[afc_le_def,afc_restrict_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem afc_basis_directed:
  afc_directed (afc_basis d)
Proof
  rw[afc_directed_def]
  >- (qexists_tac `afc_restrict d {}` >> simp[afc_basis_def] >> metis_tac[FINITE_EMPTY]) >>
  fs[afc_basis_def] >> rename1 `_ (afc_restrict d s) _` >>
  metis_tac[FINITE_UNION,SUBSET_UNION,afc_restrict_mono]
QED

Theorem afc_antisym:
  afc_le d e /\ afc_le e d ==> d = e
Proof
  simp[afc_le_def,FUN_EQ_THM] >> strip_tac >> gen_tac >>
  Cases_on `d x` >> Cases_on `e x` >> metis_tac[NOT_SOME_NONE,SOME_11]
QED

Theorem afc_basis_union:
  afc_union (afc_basis d) = d
Proof
  irule afc_antisym >> conj_tac
  >- (simp[afc_lub,afc_basis_directed,afc_basis_def] >>
      metis_tac[afc_restrict_le]) >>
  rw[afc_le_def,afc_union_value,afc_basis_directed,afc_value_def] >>
  qexists_tac `afc_restrict d {q}` >> simp[afc_restrict_def] >>
  simp[afc_basis_def] >> qexists_tac `{q}` >> simp[]
QED

Theorem afc_restrict_le_iff:
  afc_le (afc_restrict d s) e <=>
    !q a. q IN s /\ d q = SOME a ==> e q = SOME a
Proof
  simp[afc_le_def,afc_restrict_def] >> eq_tac >> rw[] >>
  BasicProvers.every_case_tac >> fs[] >> metis_tac[]
QED

(* Directedness lets finitely many concrete demands meet in one stage. *)
Theorem afc_finite_stage:
  !s. FINITE s ==> !C d. afc_directed C /\ afc_le d (afc_union C) ==>
    ?e. C e /\ afc_le (afc_restrict d s) e
Proof
  Induct_on `FINITE` >> simp[afc_restrict_le_iff] >> rpt strip_tac
  >- metis_tac[afc_directed_def] >>
  qpat_x_assum `!C d. _` (qspecl_then [`C`,`d`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  Cases_on `d e`
  >- (qexists_tac `old` >> simp[] >> metis_tac[NOT_SOME_NONE]) >>
  `afc_union C e = SOME x` by metis_tac[afc_le_def] >>
  `?extra. C extra /\ extra e = SOME x` by metis_tac[afc_value_def,afc_union_value] >>
  `?f. C f /\ afc_le old f /\ afc_le extra f` by metis_tac[afc_directed_def] >>
  qexists_tac `f` >> fs[afc_le_def] >> metis_tac[SOME_11]
QED

Definition afc_compact_def:
  afc_compact k <=> !C. afc_directed C /\ afc_le k (afc_union C) ==>
    ?d. C d /\ afc_le k d
End

Theorem afc_domain_restrict:
  afc_restrict d (afc_domain d) = d
Proof
  rw[FUN_EQ_THM,afc_domain_def,afc_restrict_def] >>
  Cases_on `d x` >> fs[]
QED

Theorem afc_restricted_domain:
  afc_domain (afc_restrict d s) SUBSET s
Proof
  rw[SUBSET_DEF,afc_domain_def,afc_restrict_def]
QED

Theorem afc_le_domain:
  afc_le d e ==> afc_domain d SUBSET afc_domain e
Proof
  simp[afc_domain_def,SUBSET_DEF,afc_le_def] >> metis_tac[]
QED

Theorem afc_compact_iff:
  afc_compact k <=> FINITE (afc_domain k)
Proof
  eq_tac >> strip_tac
  >- (qpat_x_assum `afc_compact k` (mp_tac o REWRITE_RULE [afc_compact_def]) >>
      disch_then (qspec_then `afc_basis k` mp_tac) >>
      simp[afc_basis_directed,afc_basis_union,afc_le_def] >>
      disch_then (qx_choose_then `d` strip_assume_tac) >>
      `afc_le k d` by simp[afc_le_def] >>
      drule afc_le_domain >> fs[afc_basis_def] >>
      metis_tac[SUBSET_FINITE,afc_restricted_domain,SUBSET_TRANS]) >>
  rw[afc_compact_def] >>
  mp_tac (Q.SPECL [`afc_domain k`] afc_finite_stage) >>
  simp[] >> disch_then(qspecl_then [`C`,`k`] mp_tac) >> simp[afc_domain_restrict]
QED

(* Scott open properties of this information space are precisely those
   admitting ordinary finite certificates that remain valid on extension. *)
Definition afc_open_def:
  afc_open P <=>
    (!d e. P d /\ afc_le d e ==> P e) /\
    (!C. afc_directed C /\ P (afc_union C) ==> ?d. C d /\ P d)
End

Theorem afc_basis_compact:
  afc_basis d k ==> afc_compact k /\ afc_le k d
Proof
  rw[afc_basis_def,afc_compact_iff] >- metis_tac[afc_restricted_domain,SUBSET_FINITE] >>
  simp[afc_restrict_le]
QED

Theorem afc_open_basis:
  afc_open P /\ P d ==> ?k. afc_basis d k /\ P k
Proof
  rw[afc_open_def] >>
  qpat_x_assum `!C. _` (qspec_then `afc_basis d` mp_tac) >>
  simp[afc_basis_directed,afc_basis_union]
QED

Definition afc_generated_def:
  afc_generated P d <=> ?k. afc_compact k /\ afc_le k d /\ P k
End

Theorem afc_generated_open:
  afc_open (afc_generated P)
Proof
  rw[afc_open_def,afc_generated_def]
  >- (qexists_tac `k` >> metis_tac[afc_le_trans]) >>
  qpat_assum `afc_compact k` (mp_tac o REWRITE_RULE [afc_compact_def]) >>
  disch_then (qspec_then `C` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem afc_open_certificates:
  afc_open P <=>
  (!d. P d <=> ?k. afc_compact k /\ afc_le k d /\ P k)
Proof
  reverse eq_tac
  >- (rewrite_tac[GSYM afc_generated_def,GSYM FUN_EQ_THM] >>
      metis_tac[afc_generated_open]) >>
  strip_tac >> gen_tac >> eq_tac >> strip_tac
  >- (drule_all afc_open_basis >> disch_then (qx_choose_then `k` strip_assume_tac) >>
      qexists_tac `k` >> drule afc_basis_compact >> simp[]) >>
  qpat_x_assum `afc_open P` (strip_assume_tac o REWRITE_RULE [afc_open_def]) >>
  first_x_assum irule >> qexists_tac `k` >> simp[]
QED

Theorem afc_run_mono:
  afc_le d e /\ af_run step d s t u ==> af_run step e s t u
Proof
  simp[af_run_def,af_valid_mem,afc_le_def] >> metis_tac[]
QED

Theorem afc_run_limit:
  afc_directed C ==>
   (af_run step (afc_union C) s t u <=> ?d. C d /\ af_run step d s t u)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (`FINITE (af_reads t)` by simp[af_reads_def] >>
      `afc_le (afc_union C) (afc_union C)` by simp[afc_le_def] >>
      `?d. C d /\ afc_le (afc_restrict (afc_union C) (af_reads t)) d`
        by metis_tac[afc_finite_stage] >>
      qexists_tac `d` >> fs[af_run_def,af_valid_mem,afc_restrict_le_iff] >>
      metis_tac[af_read_mem]) >>
  metis_tac[afc_run_mono,afc_upper]
QED

(* P may inspect any evidence in the receipt and the residual state.
   Requiring a final control with a particular result is one instance. *)
Definition afc_observe_def:
  afc_observe step s P d <=> ?t u. af_run step d s t u /\ P t u
End

Theorem afc_observe_open:
  afc_open (afc_observe step s P)
Proof
  simp[afc_open_def,afc_observe_def] >>
  metis_tac[afc_run_mono,afc_run_limit]
QED

Theorem afc_terminates_limit:
  afc_directed C ==>
    (afc_observe step s (λt u. step u = INL r) (afc_union C) <=>
     ?d. C d /\ afc_observe step s (λt u. step u = INL r) d)
Proof
  simp[afc_observe_def] >> metis_tac[afc_run_limit]
QED
