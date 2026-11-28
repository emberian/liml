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

Theorem is_restore_unique:
  is_restore roots J G a ∧ is_restore roots J G (b:'r sys) ⇒ a = b
Proof
  rw[is_restore_def, theorem "sys_component_equality", FUN_EQ_THM] >>
  Cases_on `x = usr` >> gvs[] >> metis_tac[mrun_det]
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

(* inside a consistent cut, records can be read off the cut's own spools *)
Theorem sub_recs:
  sub J G (s:'r sys) ∧ consistent J G ⇒ recs G (J v) = recs s.out (J v)
Proof
  rw[sub_def, consistent_def] >> irule recs_ext >> rw[] >>
  irule is_prefix_el >> simp[] >> res_tac
QED

Theorem mstep_recs:
  mstep l s (s2:'r sys) ∧ (∀u i. MEM (u,i) ids ⇒ i < LENGTH (s.out u)) ⇒
  recs s2.out ids = recs s.out ids
Proof
  rw[] >> irule recs_ext >> rw[] >> irule EQ_SYM >>
  irule is_prefix_el >> simp[] >> metis_tac[mstep_mono]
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
       ∀r'. is_restore roots J G' r' ⇒
            ∃r. mstep (Inj m) r' r ∧ is_restore roots J G r
Proof
  simp[mstep_cases] >> strip_tac >> gvs[] >>
  `G usr = s.out usr ++ [m] ∧ ∀v. J v ≼ s.hist v ∧ (v ≠ usr ⇒ G v ≼ s.out v)` by
    (gvs[sub_def, combinTheory.APPLY_UPDATE_THM] >>
     conj_asm2_tac
     >- (irule prefix_snoc >> conj_tac
         >- (first_x_assum (qspec_then `usr` mp_tac) >> simp[]) >>
         strip_tac >> qpat_x_assum `¬_` mp_tac >> simp[] >> gen_tac >>
         Cases_on `v = usr` >> gvs[]) >>
     gen_tac >> first_x_assum (qspec_then `v` mp_tac) >> rw[]) >>
  qexists_tac `(usr =+ s.out usr) G` >>
  `∀v u i. MEM (u,i) (J v) ⇒ i < LENGTH (s.out u)` by
    (rw[] >> `MEM (u,i) (s.hist v)` by metis_tac[rich_listTheory.MEM_IS_PREFIX, IS_PREFIX_APPEND, MEM_APPEND] >>
     gvs[minv_def] >> res_tac) >>
  `∀v. recs ((usr =+ s.out usr) G) (J v) = recs G (J v)` by
    (rw[] >> irule recs_ext >> rw[combinTheory.APPLY_UPDATE_THM] >>
     res_tac >> simp[EL_APPEND1]) >>
  rpt conj_tac
  >- (rw[sub_def, combinTheory.APPLY_UPDATE_THM])
  >- (gvs[local_def, combinTheory.APPLY_UPDATE_THM])
  >- (rw[consistent_def, combinTheory.APPLY_UPDATE_THM] >> gvs[consistent_def] >> res_tac)
  >- gvs[local_def, minv_def]
  >- simp[combinTheory.APPLY_UPDATE_THM]
  >- (
    rw[is_restore_def] >>
    simp[theorem "sys_component_equality", combinTheory.APPLY_UPDATE_THM] >>
    conj_tac
    >- (rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[]) >>
    rw[] >> first_x_assum drule >> gvs[combinTheory.APPLY_UPDATE_THM])
QED

Theorem peel_emt:
  minv roots (s:'r sys) ∧ mstep (Emt v) s s2 ∧ sub J G s2 ∧ ¬sub J G s ∧
  local roots J G ∧ consistent J G ⇒
  ∃G'. sub J G' s ∧ local roots J G' ∧ consistent J G' ∧
       J v = s.hist v ∧ G' v = s.out v ∧
       ∀r'. is_restore roots J G' r' ⇒
            ∃r. mstep (Emt v) r' r ∧ is_restore roots J G r
Proof
  simp[mstep_cases] >> strip_tac >> gvs[] >>
  `G v = s.out v ++ [x] ∧ ∀w. J w ≼ s.hist w ∧ (w ≠ v ⇒ G w ≼ s.out w)` by
    (gvs[sub_def, combinTheory.APPLY_UPDATE_THM] >>
     conj_asm2_tac
     >- (irule prefix_snoc >> conj_tac
         >- (first_x_assum (qspec_then `v` mp_tac) >> simp[]) >>
         strip_tac >> qpat_x_assum `¬_` mp_tac >> simp[] >> gen_tac >>
         Cases_on `v' = v` >> gvs[]) >>
     gen_tac >> first_x_assum (qspec_then `w` mp_tac) >> rw[]) >>
  `∀w u i. MEM (u,i) (J w) ⇒ i < LENGTH (s.out u)` by
    (rw[] >> `MEM (u,i) (s.hist w)` by
       metis_tac[IS_PREFIX_APPEND, MEM_APPEND] >>
     gvs[minv_def] >> res_tac) >>
  `∀w. recs G (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> rw[] >>
     Cases_on `u = v` >> gvs[]
     >- (res_tac >> simp[EL_APPEND1]) >>
     irule is_prefix_el >> gvs[consistent_def] >> res_tac >> simp[]) >>
  `J v = s.hist v` by
    (`∃t. mrun (roots v) (recs s.out (J v)) (s.out v ++ [x]) t` by
       (gvs[local_def] >> metis_tac[]) >>
     `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by
       gvs[minv_def] >>
     drule mrun_cmp >> disch_then drule >>
     impl_tac >- simp[recs_prefix] >>
     strip_tac
     >- (imp_res_tac IS_PREFIX_LENGTH >> gvs[] >>
         metis_tac[IS_PREFIX_LENGTH_ANTI, LESS_EQUAL_ANTISYM]) >>
     imp_res_tac IS_PREFIX_LENGTH >> gvs[]) >>
  qexists_tac `(v =+ s.out v) G` >>
  `∀w. recs ((v =+ s.out v) G) (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> rw[combinTheory.APPLY_UPDATE_THM] >>
     irule is_prefix_el >> gvs[consistent_def] >> res_tac >> simp[]) >>
  rpt conj_tac
  >- (rw[sub_def, combinTheory.APPLY_UPDATE_THM])
  >- (gvs[local_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[minv_def] >>
      metis_tac[])
  >- (rw[consistent_def, combinTheory.APPLY_UPDATE_THM] >> gvs[consistent_def] >>
      res_tac)
  >- simp[]
  >- simp[combinTheory.APPLY_UPDATE_THM]
  >- (
    rw[is_restore_def] >>
    `r'.pos v = s.pos v` by
      (irule mrun_det >> gvs[minv_def, combinTheory.APPLY_UPDATE_THM] >>
       first_x_assum (qspec_then `v` mp_tac) >> simp[] >> metis_tac[]) >>
    simp[is_restore_def, combinTheory.APPLY_UPDATE_THM] >>
    conj_tac
    >- (rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[]) >>
    rw[] >> gvs[]
    >- (irule mrun_emit_snoc >> gvs[minv_def] >> metis_tac[]) >>
    first_x_assum drule >> gvs[combinTheory.APPLY_UPDATE_THM])
QED

Theorem peel_dlv:
  minv roots (s:'r sys) ∧ mstep (Dlv v u i) s s2 ∧ sub J G s2 ∧ ¬sub J G s ∧
  local roots J G ∧ consistent J G ⇒
  ∃J'. sub J' G s ∧ local roots J' G ∧ consistent J' G ∧
       J' v = s.hist v ∧ G v = s.out v ∧
       ∀r'. is_restore roots J' G r' ⇒
            ∃r. mstep (Dlv v u i) r' r ∧ is_restore roots J G r
Proof
  simp[mstep_cases] >> strip_tac >> gvs[] >>
  qabbrev_tac `v = dest (EL i (s.out u))` >>
  `J v = s.hist v ++ [(u,i)] ∧ ∀w. G w ≼ s.out w ∧ (w ≠ v ⇒ J w ≼ s.hist w)` by
    (gvs[sub_def, combinTheory.APPLY_UPDATE_THM] >>
     conj_asm2_tac
     >- (irule prefix_snoc >> conj_tac
         >- (first_x_assum (qspec_then `v` mp_tac) >> simp[]) >>
         strip_tac >> qpat_x_assum `¬_` mp_tac >> simp[] >> gen_tac >>
         Cases_on `v' = v` >> gvs[]) >>
     gen_tac >> first_x_assum (qspec_then `w` mp_tac) >> rw[]) >>
  `∀w. recs G (J w) = recs s.out (J w)` by
    (gen_tac >> irule recs_ext >> rw[] >>
     irule is_prefix_el >> gvs[consistent_def] >> res_tac >> simp[]) >>
  `G v = s.out v` by
    (`∃t. mrun (roots v) (recs s.out (s.hist v ++ [(u,i)])) (G v) t` by
       (gvs[local_def] >> metis_tac[]) >>
     `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by
       gvs[minv_def] >>
     drule mrun_cmp >> disch_then drule >>
     impl_tac >- (simp[] >> disj1_tac >> irule recs_prefix >> simp[]) >>
     strip_tac
     >- metis_tac[IS_PREFIX_ANTISYM] >>
     imp_res_tac IS_PREFIX_LENGTH >> gvs[]) >>
  qexists_tac `(v =+ s.hist v) J` >>
  `∀w. recs G (((v =+ s.hist v) J) w) = recs s.out (((v =+ s.hist v) J) w)` by
    (gen_tac >> irule recs_ext >> rw[combinTheory.APPLY_UPDATE_THM] >>
     irule is_prefix_el >> gvs[consistent_def] >> res_tac >> gvs[]) >>
  rpt conj_tac
  >- (rw[sub_def, combinTheory.APPLY_UPDATE_THM])
  >- (gvs[local_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[minv_def] >>
      metis_tac[])
  >- (rw[consistent_def, combinTheory.APPLY_UPDATE_THM] >> gvs[consistent_def] >>
      res_tac >> gvs[])
  >- simp[combinTheory.APPLY_UPDATE_THM]
  >- simp[]
  >- (
    rw[is_restore_def] >>
    `r'.pos v = s.pos v` by
      (irule mrun_det >> gvs[minv_def, combinTheory.APPLY_UPDATE_THM] >>
       first_x_assum (qspec_then `v` mp_tac) >> simp[] >> metis_tac[]) >>
    simp[is_restore_def, combinTheory.APPLY_UPDATE_THM] >>
    `i < LENGTH (r'.out u) ∧ EL i (r'.out u) = EL i (s.out u)` by
      (gvs[consistent_def] >>
       `i < LENGTH (r'.out u)` by (first_x_assum irule >> qexists_tac `v` >> simp[]) >>
       simp[] >> irule is_prefix_el >> simp[]) >>
    simp[] >> rpt conj_tac
    >- (rw[combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
        `MEM (u,i) (s.hist w)` by metis_tac[IS_PREFIX_APPEND, MEM_APPEND] >>
        metis_tac[])
    >- (rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[]) >>
    rw[] >> gvs[]
    >- (simp[recs_snoc] >> irule mrun_jget_snoc >> gvs[minv_def] >> metis_tac[]) >>
    first_x_assum drule >> gvs[combinTheory.APPLY_UPDATE_THM])
QED

(* ---------- the cut theorems ---------- *)

(* A local consistent cut of a reachable state restores to a reachable
   state, and the state the cut was taken from is reachable from it. *)
Theorem cut_reachable:
  ∀s. reach roots (s:'r sys) ⇒
    ∀J G r.
      sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
      reach roots r ∧ msteps r s
Proof
  simp[reach_def, msteps_def] >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (
    rpt gen_tac >> strip_tac >>
    `J = (minit roots).hist ∧ G = (minit roots).out` by
      (gvs[sub_def, minit_def, FUN_EQ_THM]) >>
    `is_restore roots J G (minit roots)` by
      (gvs[] >> irule capture_restore >> simp[minv_init]) >>
    `r = minit roots` by metis_tac[is_restore_unique] >> simp[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `mstep l s s2` >>
  Cases_on `sub J G s`
  >- (first_x_assum drule_all >> strip_tac >> simp[] >>
      irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> metis_tac[]) >>
  `minv roots s` by (irule reach_minv >> simp[reach_def, msteps_def]) >>
  `∃J' G'. sub J' G' s ∧ local roots J' G' ∧ consistent J' G' ∧
           J' (vat_of l) = s.hist (vat_of l) ∧ G' (vat_of l) = s.out (vat_of l) ∧
           ∀r'. is_restore roots J' G' r' ⇒
                ∃r. mstep l r' r ∧ is_restore roots J G r` by
    (Cases_on `l` >> simp[vat_of_def]
     >- (drule_all peel_inj >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[])
     >- (drule_all peel_emt >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[])
     >- (drule_all peel_dlv >> strip_tac >> qexistsl_tac [`J'`,`G`] >> simp[])) >>
  drule is_restore_exists >> strip_tac >>
  rename1 `is_restore roots J' G' r1` >>
  first_x_assum drule >> strip_tac >>
  `r' = r` by metis_tac[is_restore_unique] >> gvs[] >>
  first_x_assum (qspecl_then [`J'`,`G'`,`r1`] mp_tac) >> simp[] >> strip_tac >>
  conj_tac
  >- (irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> metis_tac[]) >>
  irule (SRULE [msteps_def] msteps_slide) >>
  qexistsl_tac [`r1`,`l`,`s`] >> gvs[is_restore_def]
QED

(* The restore of a cut that is not consistent is not a state of the system:
   some vat has consumed a message that nobody has sent. *)
Theorem cut_inconsistent:
  is_restore roots J G (r:'r sys) ∧ ¬consistent J G ⇒ ¬reach roots r
Proof
  rw[consistent_def, is_restore_def] >> strip_tac >>
  drule reach_minv >> rw[minv_def] >> metis_tac[NOT_LESS]
QED
