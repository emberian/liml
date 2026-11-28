(*
  Captures, cuts and live restore, for a system of vats (vatSys).

  A capture of a system is its histories and spools: for each vat the list of
  message identities it has consumed, and the list of messages it has
  emitted.  It does not contain any continuation.  Both components are
  append-only logs, so copying them from a running system at different
  moments yields, for each vat, a prefix of each: a cut.

    local roots J G        each vat's pair (J v, G v) is a point on that
                           vat's own run: its tree, fed the records of J v,
                           emits exactly G v and stops somewhere.
    consistent J G         every message some vat consumed inside the cut was
                           emitted inside the cut.
    is_restore roots J G r r is the live restore of the cut: histories J,
                           spools G, and every vat standing where its tree
                           stands after replaying J v.

  cut_reachable: a local consistent cut of a reachable state restores to a
  state the system could have been in, and from which the state it actually
  was in can still be reached.  cut_inconsistent: the restore of a cut that
  is not consistent is not a state of the system at all.
*)
Theory vatCut
Ancestors
  itree itreeResidual ffi words vatNode vatSys
Libs
  preamble

Definition sub_def:
  sub J G (s:'r sys) ⇔ ∀v. J v ≼ s.hist v ∧ G v ≼ s.out v
End

Definition local_def:
  local (roots:word8 -> 'r vtree) J G ⇔
    J usr = [] ∧
    ∀v. v ≠ usr ⇒ ∃t. mrun (roots v) (recs G (J v)) (G v) t
End

Definition consistent_def:
  consistent (J:word8 -> (word8 # num) list) (G:word8 -> word8 list list) ⇔
    ∀v u i. MEM (u,i) (J v) ⇒ i < LENGTH (G u)
End

Definition is_restore_def:
  is_restore roots J G (r:'r sys) ⇔
    r.hist = J ∧ r.out = G ∧ r.pos usr = roots usr ∧
    ∀v. v ≠ usr ⇒ mrun (roots v) (recs G (J v)) (G v) (r.pos v)
End

Theorem restore_pos:
  ∀roots J G r v.
    is_restore roots J G (r:'r sys) ∧ v ≠ usr ⇒
    mrun (roots v) (recs G (J v)) (G v) (r.pos v)
Proof
  simp[is_restore_def]
QED

Theorem is_restore_unique:
  is_restore roots J G a ∧ is_restore roots J G (b:'r sys) ⇒ a = b
Proof
  rw[is_restore_def, sys_component_equality] >>
  simp[FUN_EQ_THM] >> gen_tac >> rename1 `a.pos w = b.pos w` >>
  Cases_on `w = usr` >> gvs[] >> metis_tac[mrun_det]
QED

Theorem is_restore_exists:
  local roots J G ⇒ ∃r:'r sys. is_restore roots J G r
Proof
  rw[local_def, is_restore_def] >>
  qexists_tac `<| pos := (λv. if v = usr then roots usr
                              else @t. mrun (roots v) (recs G (J v)) (G v) t);
                  out := G; hist := J |>` >>
  rw[] >> SELECT_ELIM_TAC >> simp[]
QED

(* capture then restore is the identity: the continuation is a function of
   the logs *)
Theorem capture_restore:
  minv roots (s:'r sys) ⇒ is_restore roots s.hist s.out s
Proof
  simp[minv_def, is_restore_def]
QED

Theorem prefix_snoc[local]:
  l ≼ a ++ [x] ∧ ¬(l ≼ a) ⇒ l = a ++ [x]
Proof
  rw[IS_PREFIX_APPEND] >>
  Cases_on `l'` using SNOC_CASES >> gvs[SNOC_APPEND] >>
  gvs[APPEND_ASSOC] >>
  qpat_x_assum `_ = _` mp_tac >>
  rewrite_tac[GSYM SNOC_APPEND, GSYM APPEND_SNOC] >>
  rw[] >> gvs[]
QED

Theorem prefix_el[local]:
  l1 ≼ l2 ∧ n < LENGTH l1 ⇒ EL n l1 = EL n l2
Proof
  rw[IS_PREFIX_APPEND] >> simp[EL_APPEND1]
QED

Theorem mem_prefix[local]:
  a ≼ b ∧ MEM x a ⇒ MEM x b
Proof
  rw[IS_PREFIX_APPEND] >> simp[]
QED

(* inside a consistent cut, records can be read off the cut's own spools *)
Theorem sub_recs:
  sub J G (s:'r sys) ∧ consistent J G ⇒ recs G (J v) = recs s.out (J v)
Proof
  rw[sub_def, consistent_def] >> irule recs_ext >> rw[] >>
  irule prefix_el >> simp[] >> res_tac
QED

Theorem mstep_recs:
  mstep l s (s2:'r sys) ∧ (∀u i. MEM (u,i) ids ⇒ i < LENGTH (s.out u)) ⇒
  recs s2.out ids = recs s.out ids
Proof
  rw[] >> irule recs_ext >> rw[] >> irule EQ_SYM >>
  irule prefix_el >> simp[] >> metis_tac[mstep_mono]
QED

val upd = combinTheory.APPLY_UPDATE_THM;

(* a cut that contains the last step: which log holds it *)
Theorem sub_out_snoc:
  sub J G s2 ∧ ¬sub J G (s:'r sys) ∧ s2.hist = s.hist ∧
  s2.out = (v =+ s.out v ++ [x]) s.out ⇒
  G v = s.out v ++ [x] ∧ (∀w. J w ≼ s.hist w) ∧ (∀w. w ≠ v ⇒ G w ≼ s.out w)
Proof
  strip_tac >>
  `∀w. J w ≼ s.hist w` by metis_tac[sub_def] >>
  `G v ≼ s.out v ++ [x]` by
    (`G v ≼ s2.out v` by metis_tac[sub_def] >>
     gvs[combinTheory.APPLY_UPDATE_THM]) >>
  `∀w. w ≠ v ⇒ G w ≼ s.out w` by
    (rpt strip_tac >> `G w ≼ s2.out w` by metis_tac[sub_def] >>
     gvs[combinTheory.APPLY_UPDATE_THM]) >>
  simp[] >> irule prefix_snoc >> simp[] >> strip_tac >>
  qpat_x_assum `¬sub J G s` mp_tac >> simp[sub_def] >> gen_tac >>
  rename1 `G w ≼ s.out w` >> Cases_on `w = v` >> gvs[]
QED

Theorem sub_hist_snoc:
  sub J G s2 ∧ ¬sub J G (s:'r sys) ∧ s2.out = s.out ∧
  s2.hist = (v =+ s.hist v ++ [e]) s.hist ⇒
  J v = s.hist v ++ [e] ∧ (∀w. G w ≼ s.out w) ∧ (∀w. w ≠ v ⇒ J w ≼ s.hist w)
Proof
  strip_tac >>
  `∀w. G w ≼ s.out w` by metis_tac[sub_def] >>
  `J v ≼ s.hist v ++ [e]` by
    (`J v ≼ s2.hist v` by metis_tac[sub_def] >>
     gvs[combinTheory.APPLY_UPDATE_THM]) >>
  `∀w. w ≠ v ⇒ J w ≼ s.hist w` by
    (rpt strip_tac >> `J w ≼ s2.hist w` by metis_tac[sub_def] >>
     gvs[combinTheory.APPLY_UPDATE_THM]) >>
  simp[] >> irule prefix_snoc >> simp[] >> strip_tac >>
  qpat_x_assum `¬sub J G s` mp_tac >> simp[sub_def] >> gen_tac >>
  rename1 `J w ≼ s.hist w` >> Cases_on `w = v` >> gvs[]
QED

(* ---------- removing the last event of a run from a cut ---------- *)

(* If the last step of a run is inside the cut, the cut without that step is
   again a local consistent cut, it holds everything the stepping vat did
   before, and its restore takes the same step to the restore of the cut. *)

Theorem peel_inj:
  minv roots (s:'r sys) ∧ mstep (Inj m) s s2 ∧ sub J G s2 ∧ ¬sub J G s ∧
  local roots J G ∧ consistent J G ⇒
  ∃G'. sub J G' s ∧ local roots J G' ∧ consistent J G' ∧
       J usr = s.hist usr ∧ G' usr = s.out usr ∧
       (∀w. w ≠ usr ⇒ G' w = G w) ∧
       ∀r'. is_restore roots J G' r' ⇒
            ∃r. mstep (Inj m) r' r ∧ is_restore roots J G r
Proof
  strip_tac >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  `s2.hist = s.hist ∧ s2.out = (usr =+ s.out usr ++ [m]) s.out` by simp[] >>
  drule_all sub_out_snoc >> strip_tac >>
  qpat_x_assum `s2 = _` SUBST_ALL_TAC >>
  qexists_tac `(usr =+ s.out usr) G` >>
  `∀v u i. MEM (u,i) (J v) ⇒ i < LENGTH (s.out u)` by
    (rw[] >> `MEM (u,i) (s.hist v)` by metis_tac[mem_prefix] >>
     gvs[minv_def] >> res_tac) >>
  `∀v. recs ((usr =+ s.out usr) G) (J v) = recs G (J v)` by
    (rw[] >> irule recs_ext >> rw[upd] >> res_tac >> simp[EL_APPEND1]) >>
  rpt conj_tac
  >- (rw[sub_def, upd] >> rw[] >> gvs[])
  >- (gvs[local_def] >> rw[upd] >> gvs[])
  >- (rw[consistent_def, upd] >> metis_tac[consistent_def])
  >- gvs[local_def, minv_def]
  >- simp[upd]
  >- simp[upd]
  >- (rw[is_restore_def] >> simp[mstep_cases, is_restore_def, upd] >>
      rw[] >> first_x_assum drule >> simp[upd])
QED

Theorem peel_emt:
  minv roots (s:'r sys) ∧ mstep (Emt v) s s2 ∧ sub J G s2 ∧ ¬sub J G s ∧
  local roots J G ∧ consistent J G ⇒
  ∃G'. sub J G' s ∧ local roots J G' ∧ consistent J G' ∧
       J v = s.hist v ∧ G' v = s.out v ∧
       (∀w. w ≠ v ⇒ G' w = G w) ∧
       ∀r'. is_restore roots J G' r' ⇒
            ∃r. mstep (Emt v) r' r ∧ is_restore roots J G r
Proof
  strip_tac >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  `s2.hist = s.hist ∧ s2.out = (v =+ s.out v ++ [x]) s.out` by simp[] >>
  drule_all sub_out_snoc >> strip_tac >>
  qpat_x_assum `s2 = _` SUBST_ALL_TAC >>
  `∀w u i. MEM (u,i) (J w) ⇒ i < LENGTH (s.out u)` by
    (rw[] >> `MEM (u,i) (s.hist w)` by metis_tac[mem_prefix] >>
     gvs[minv_def] >> res_tac) >>
  `∀w u i. MEM (u,i) (J w) ⇒ EL i (G u) = EL i (s.out u)` by
    (rw[] >> Cases_on `u = v` >> gvs[]
     >- (res_tac >> simp[EL_APPEND1]) >>
     irule prefix_el >> metis_tac[consistent_def]) >>
  `∀w. recs G (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> metis_tac[]) >>
  `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by
    gvs[minv_def] >>
  `J v = s.hist v` by
    (`∃t. mrun (roots v) (recs s.out (J v)) (s.out v ++ [x]) t` by
       (gvs[local_def] >> metis_tac[]) >>
     `recs s.out (J v) ≼ recs s.out (s.hist v)` by
       (irule recs_prefix >> simp[]) >>
     `LENGTH (J v) ≤ LENGTH (s.hist v)` by metis_tac[IS_PREFIX_LENGTH] >>
     qspecl_then [`roots v`,`recs s.out (s.hist v)`,`s.out v`,`s.pos v`]
       mp_tac mrun_cmp >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`recs s.out (J v)`,`s.out v ++ [x]`,`t`] mp_tac) >>
     impl_tac >- simp[] >>
     strip_tac >> imp_res_tac IS_PREFIX_LENGTH >> gvs[] >>
     irule (iffLR IS_PREFIX_LENGTH_ANTI) >> simp[]) >>
  qexists_tac `(v =+ s.out v) G` >>
  `∀w. recs ((v =+ s.out v) G) (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> rw[upd] >> metis_tac[]) >>
  rpt conj_tac
  >- (rw[sub_def, upd] >> rw[] >> gvs[])
  >- (gvs[local_def] >> rw[upd] >> gvs[] >> metis_tac[])
  >- (rw[consistent_def, upd] >> metis_tac[consistent_def])
  >- simp[]
  >- simp[upd]
  >- simp[upd]
  >- (
    rw[is_restore_def] >> gvs[upd] >>
    `r'.pos v = s.pos v` by metis_tac[mrun_det] >>
    simp[mstep_cases, is_restore_def, upd] >>
    rw[] >> gvs[] >>
    TRY (irule mrun_emit_snoc >> metis_tac[] >> NO_TAC) >>
    first_x_assum drule >> simp[])
QED

Theorem peel_dlv:
  minv roots (s:'r sys) ∧ mstep (Dlv v u i) s s2 ∧ sub J G s2 ∧ ¬sub J G s ∧
  local roots J G ∧ consistent J G ⇒
  ∃J'. sub J' G s ∧ local roots J' G ∧ consistent J' G ∧
       J' v = s.hist v ∧ G v = s.out v ∧
       (∀w. w ≠ v ⇒ J' w = J w) ∧
       ∀r'. is_restore roots J' G r' ⇒
            ∃r. mstep (Dlv v u i) r' r ∧ is_restore roots J G r
Proof
  strip_tac >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  `s2.out = s.out ∧ s2.hist = (v =+ s.hist v ++ [(u,i)]) s.hist` by simp[] >>
  drule_all sub_hist_snoc >> strip_tac >>
  qpat_x_assum `s2 = _` SUBST_ALL_TAC >>
  `∀w u i. MEM (u,i) (J w) ⇒ EL i (G u) = EL i (s.out u)` by
    (rw[] >> irule prefix_el >> metis_tac[consistent_def]) >>
  `∀w. recs G (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> metis_tac[]) >>
  `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by
    gvs[minv_def] >>
  `G v = s.out v` by
    (`∃t. mrun (roots v) (recs s.out (s.hist v ++ [(u,i)])) (G v) t` by
       (gvs[local_def] >> metis_tac[]) >>
     qspecl_then [`roots v`,`recs s.out (s.hist v)`,`s.out v`,`s.pos v`]
       mp_tac mrun_cmp >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`recs s.out (s.hist v ++ [(u,i)])`,`G v`,`t`] mp_tac) >>
     impl_tac >- simp[recs_snoc] >>
     strip_tac >- metis_tac[IS_PREFIX_ANTISYM] >>
     imp_res_tac IS_PREFIX_LENGTH >> gvs[recs_snoc]) >>
  qexists_tac `(v =+ s.hist v) J` >>
  `∀w a j. MEM (a,j) (((v =+ s.hist v) J) w) ⇒ MEM (a,j) (J w)` by
    (rw[upd] >> gvs[]) >>
  `∀w. recs G (((v =+ s.hist v) J) w) = recs s.out (((v =+ s.hist v) J) w)` by
    (gen_tac >> irule recs_ext >> metis_tac[]) >>
  rpt conj_tac
  >- (rw[sub_def, upd] >> rw[] >> gvs[])
  >- (gvs[local_def] >> rw[upd] >> gvs[] >> metis_tac[])
  >- (rw[consistent_def] >> metis_tac[consistent_def])
  >- simp[upd]
  >- simp[]
  >- simp[upd]
  >- (
    rpt strip_tac >>
    `v ≠ usr` by metis_tac[] >>
    qspecl_then [`roots`,`(v =+ s.hist v) J`,`G`,`r'`,`v`] mp_tac restore_pos >>
    simp[upd] >> strip_tac >>
    `r'.pos v = s.pos v` by metis_tac[mrun_det] >>
    `r'.hist = (v =+ s.hist v) J ∧ r'.out = G ∧ r'.pos usr = roots usr` by
      metis_tac[is_restore_def] >>
    `i < LENGTH (G u) ∧ EL i (G u) = EL i (s.out u)` by
      (`MEM (u,i) (J v)` by simp[] >> metis_tac[consistent_def]) >>
    `∀w. ¬MEM (u,i) (if v = w then s.hist w else J w)` by
      (rw[] >> metis_tac[mem_prefix]) >>
    `∀w. w ≠ usr ∧ w ≠ v ⇒ mrun (roots w) (recs s.out (J w)) (G w) (r'.pos w)` by
      (rpt strip_tac >>
       qspecl_then [`roots`,`(v =+ s.hist v) J`,`G`,`r'`,`w`] mp_tac restore_pos >>
       simp[upd]) >>
    `mrun (roots v) (recs s.out (J v)) (G v)
       (k (INR (rec_of u i (EL i (s.out u)))))` by
      (simp[recs_snoc] >> irule mrun_jget_snoc >> metis_tac[]) >>
    `(v =+ s.hist v ++ [(u,i)]) J = J` by
      (rw[FUN_EQ_THM, upd] >> rw[] >> gvs[]) >>
    simp[mstep_cases, is_restore_def, upd, PULL_EXISTS] >>
    qexistsl_tac [`b`,`k`] >> gvs[upd] >> rw[] >> gvs[])
QED

(* ---------- the cut theorems ---------- *)

Theorem cut_reachable_gen[local]:
  ∀a s. (λa (b:'r sys). ∃l. mstep l a b)꙳ a s ⇒
    minv roots a ⇒
    minv roots s ∧ (∀v. a.hist v ≼ s.hist v ∧ a.out v ≼ s.out v) ∧
    ∀J G r.
      (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧
      sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
      (λa b. ∃l. mstep l a b)꙳ a r ∧
      (λa b. ∃l. mstep l a b)꙳ r s
Proof
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (
    rpt gen_tac >> strip_tac >> simp[] >> rpt gen_tac >> strip_tac >>
    `J = a.hist ∧ G = a.out` by
      (simp[FUN_EQ_THM] >> metis_tac[sub_def, IS_PREFIX_ANTISYM]) >>
    `is_restore roots J G a` by (gvs[] >> irule capture_restore >> simp[]) >>
    `r = a` by metis_tac[is_restore_unique] >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  rename1 `mstep l s1 s2` >>
  conj_asm1_tac >- metis_tac[minv_step] >>
  conj_asm1_tac >- metis_tac[mstep_mono, IS_PREFIX_TRANS] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sub J G s1`
  >- (first_x_assum drule_all >> strip_tac >> simp[] >>
      irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> metis_tac[]) >>
  `∃J' G'. sub J' G' s1 ∧ local roots J' G' ∧ consistent J' G' ∧
           J' (vat_of l) = s1.hist (vat_of l) ∧ G' (vat_of l) = s1.out (vat_of l) ∧
           (∀w. a.hist w ≼ J' w ∧ a.out w ≼ G' w) ∧
           ∀r'. is_restore roots J' G' r' ⇒
                ∃r. mstep l r' r ∧ is_restore roots J G r` by
    (Cases_on `l` >> simp[vat_of_def]
     >- (drule_all peel_inj >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[] >>
         metis_tac[])
     >- (drule_all peel_emt >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[] >>
         metis_tac[])
     >- (drule_all peel_dlv >> strip_tac >> qexistsl_tac [`J'`,`G`] >> simp[] >>
         metis_tac[])) >>
  `∃r1. is_restore roots J' G' r1` by metis_tac[is_restore_exists] >>
  `∃r0. mstep l r1 r0 ∧ is_restore roots J G r0` by metis_tac[] >>
  `r0 = r` by metis_tac[is_restore_unique] >> gvs[] >>
  first_x_assum (qspecl_then [`J'`,`G'`,`r1`] mp_tac) >> simp[] >> strip_tac >>
  conj_tac
  >- (irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> metis_tac[]) >>
  irule (SRULE [msteps_def] msteps_slide) >>
  qexistsl_tac [`r1`,`l`,`s1`] >> gvs[is_restore_def]
QED

(* The cut theorem from any state that is a replay of its logs under the
   code `roots` (for instance the state just after an upgrade): a local
   consistent cut that contains the logs of a restores to a state reachable
   from a, and the state the cut was taken from is reachable from it. *)
Theorem cut_reachable_from:
  minv roots (a:'r sys) ∧ msteps a s ∧
  (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧
  sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
  msteps a r ∧ msteps r s
Proof
  rw[msteps_def] >> metis_tac[cut_reachable_gen]
QED

(* A local consistent cut of a reachable state restores to a reachable
   state, and the state the cut was taken from is reachable from it. *)
Theorem cut_reachable:
  reach roots (s:'r sys) ∧
  sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
  reach roots r ∧ msteps r s
Proof
  strip_tac >> gvs[reach_def] >>
  `∀v. (minit roots).hist v ≼ J v ∧ (minit roots).out v ≼ G v` by
    simp[minit_def] >>
  metis_tac[cut_reachable_from, minv_init]
QED

(* The restore of a cut that is not consistent is not a state of the system:
   some vat has consumed a message that nobody has sent. *)
Theorem cut_inconsistent:
  is_restore roots J G (r:'r sys) ∧ ¬consistent J G ⇒ ¬reach roots r
Proof
  rw[consistent_def, is_restore_def] >> strip_tac >>
  drule reach_minv >> rw[minv_def] >> metis_tac[NOT_LESS]
QED
