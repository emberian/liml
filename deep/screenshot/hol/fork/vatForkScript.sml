(*
  Forking a running interface, holding its outputs back, and choosing which
  branch happens.

  The interface is a system of vats (vatSys).  A message whose destination
  satisfies ww is addressed to the outside world: it leaves the machine when
  it is released, and only then.

  Part 1 (runs that remember what they said).  hrun ww a h s: a run of the
  system from a to s whose world-addressed emits, in the order they were
  made, are h; each entry is (vat, index in its spool, message), the index
  being the vat's turn number for that message.  hrun_exact: per vat, h is
  exactly the world-addressed part of what the vat added to its spool, each
  message once, in order.  hrun_project: for a local consistent cut of the
  end state that contains the start, the run splits into a run up to the
  restore of the cut whose outputs are the entries of h inside the cut, in
  the same order, and a run from there to the end with the others.  (The
  order-preserving form of vatCut.cut_reachable.)

  Part 2 (guessed inputs).  A branch runs on guessed inputs: injections into
  its own copy of the user spool.  fits R J G: every user message consumed
  inside the cut is, in every byte its consumer reads, the real input R has
  at that index.  respell: a run on guesses that fit R becomes a run on R,
  with the same outputs, the same histories and continuations, and no
  injections (the real inputs were already there).

  Part 3 (the fork machine).  fork_refines: whatever is forked, speculated,
  discarded and enacted, the world log is the observation of one run of the
  system on the inputs that really arrived, and the trunk is that run's
  state.  fork_exact: each world-addressed output of the trunk is in the log
  once, in order, with its turn number.  fork_held_unseen: an output a branch
  holds has a turn number the world has not seen.  fork_enact_whole: a
  branch whose guesses all fit can be enacted whole.

  vatForkEnact: what a branch that guessed partly wrong can still enact, and
  the reply slot of a pending request.  vatForkMerge: when two branches merge.
*)
Theory vatFork
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut
Libs
  preamble

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---------- part 1: runs with their world outputs ---------- *)

(* the world-addressed output of one step: (vat, turn number, message) *)
Definition outs_def:
  outs ww (Emt v) (s:'r sys) (s2:'r sys) =
    (if ww (dest (LAST (s2.out v)))
     then [(v, LENGTH (s.out v), LAST (s2.out v))] else []) ∧
  outs ww (Inj m) s s2 = [] ∧
  outs ww (Dlv v u i) s s2 = []
End

Definition ostep_def:
  ostep ww (x:'r sys # (word8 # num # word8 list) list) y ⇔
    ∃l. mstep l (FST x) (FST y) ∧ SND y = SND x ++ outs ww l (FST x) (FST y)
End

Definition hrun_def:
  hrun ww a h (s:'r sys) ⇔ RTC (ostep ww) (a,[]) (s,h)
End

Theorem ostep_shift:
  ∀x y. RTC (ostep ww) x y ⇒
    ∃d. SND y = SND x ++ d ∧
        ∀h1. RTC (ostep ww) (FST x, h1) (FST (y:'r sys # (word8 # num # word8 list) list), h1 ++ d)
Proof
  ho_match_mp_tac RTC_INDUCT >> conj_tac
  >- (rw[] >> qexists_tac `[]` >> simp[RTC_REFL]) >>
  qx_genl_tac [`p`,`q`,`z`] >> strip_tac >>
  qpat_x_assum `ostep _ _ _` (strip_assume_tac o SRULE [ostep_def]) >>
  qexists_tac `outs ww l (FST p) (FST q) ++ d` >> simp[] >>
  gen_tac >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `(FST q, h1 ++ outs ww l (FST p) (FST q))` >>
  conj_tac >- (simp[ostep_def] >> metis_tac[]) >>
  first_x_assum (qspec_then `h1 ++ outs ww l (FST p) (FST q)` mp_tac) >>
  simp[]
QED

Theorem ostep_msteps:
  ∀x y. RTC (ostep ww) x y ⇒ msteps (FST x) (FST (y:'r sys # (word8 # num # word8 list) list))
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[msteps_def, RTC_REFL] >>
  gvs[ostep_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> metis_tac[]
QED

Theorem hrun_nil:
  hrun ww a [] (a:'r sys)
Proof
  simp[hrun_def]
QED

Theorem hrun_snoc:
  hrun ww a h s1 ∧ mstep l s1 (s2:'r sys) ⇒ hrun ww a (h ++ outs ww l s1 s2) s2
Proof
  rw[hrun_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >>
  qexists_tac `(s1,h)` >> simp[ostep_def] >> metis_tac[]
QED

Theorem hrun_trans:
  hrun ww a h1 b ∧ hrun ww b h2 (c:'r sys) ⇒ hrun ww a (h1 ++ h2) c
Proof
  rw[hrun_def] >>
  qpat_x_assum `RTC _ (b,[]) _` (strip_assume_tac o MATCH_MP ostep_shift) >>
  gvs[] >> irule RTC_RTC >> qexists_tac `(b,h1)` >> simp[]
QED

Theorem hrun_msteps:
  hrun ww a h (s:'r sys) ⇒ msteps a s
Proof
  rw[hrun_def] >> drule ostep_msteps >> simp[]
QED

(* induction from the end of a run *)
Theorem hrun_right_ind:
  ∀ww P.
    (∀a. P a [] a) ∧
    (∀a h s1 l s2. hrun ww a h s1 ∧ P a h s1 ∧ mstep l s1 s2 ⇒
                   P a (h ++ outs ww l s1 s2) s2) ⇒
    ∀a h (s:'r sys). hrun ww a h s ⇒ P a h s
Proof
  rpt gen_tac >> strip_tac >> simp[hrun_def] >>
  `∀x y. RTC (ostep ww) x y ⇒ SND x = [] ⇒ P (FST x) (SND y) (FST (y:'r sys # (word8 # num # word8 list) list))`
    suffices_by (rw[] >> first_x_assum drule >> simp[]) >>
  ho_match_mp_tac RTC_STRONG_INDUCT_RIGHT1 >> rw[] >>
  rename1 `ostep ww y z` >>
  PairCases_on `x` >> PairCases_on `y` >> PairCases_on `z` >> gvs[ostep_def] >>
  first_x_assum irule >> gvs[hrun_def] >> metis_tac[]
QED

Theorem mem_outs:
  mstep l s (s2:'r sys) ∧ MEM e (outs ww l s s2) ⇒
  ∃v x. l = Emt v ∧ v ≠ usr ∧ ww (dest x) ∧ e = (v, LENGTH (s.out v), x) ∧
        s2.out = (v =+ s.out v ++ [x]) s.out
Proof
  rw[mstep_cases] >> gvs[outs_def, upd] >>
  Cases_on `ww (dest x)` >> gvs[]
QED

Theorem hrun_idx:
  ∀a h s. hrun ww a h (s:'r sys) ⇒
    ∀v k x. MEM (v,k,x) h ⇒
      v ≠ usr ∧ LENGTH (a.out v) ≤ k ∧ k < LENGTH (s.out v) ∧
      EL k (s.out v) = x ∧ ww (dest x)
Proof
  ho_match_mp_tac hrun_right_ind >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 `mstep l s1 s2` >> rpt gen_tac >>
  `msteps a s1` by metis_tac[hrun_msteps] >>
  `∀v. a.out v ≼ s1.out v` by metis_tac[msteps_mono] >>
  `∀v. s1.out v ≼ s2.out v` by metis_tac[mstep_mono] >>
  strip_tac >> gvs[MEM_APPEND]
  >- (first_x_assum drule >> strip_tac >>
      `∃t. s2.out v = s1.out v ++ t` by metis_tac[IS_PREFIX_APPEND] >>
      gvs[EL_APPEND1]) >>
  `∀v. LENGTH (a.out v) ≤ LENGTH (s1.out v)` by metis_tac[IS_PREFIX_LENGTH] >>
  drule_all mem_outs >> strip_tac >> gvs[upd, EL_APPEND2]
QED

(* the world-addressed messages of a segment of a spool, with their indices *)
Definition wsel_def:
  wsel ww v (k:num) [] = [] ∧
  wsel ww v k (x::xs) =
    (if ww (dest x) then [(v:word8,k,x:word8 list)] else []) ++ wsel ww v (k+1) xs
End

Theorem wsel_append:
  ∀xs k. wsel ww v k (xs ++ ys) = wsel ww v k xs ++ wsel ww v (k + LENGTH xs) ys
Proof
  Induct >> rw[wsel_def, ADD1]
QED

Theorem hrun_exact:
  ∀a h s. hrun ww a h (s:'r sys) ⇒
    ∀v. v ≠ usr ⇒
      FILTER (λe. FST e = v) h =
      wsel ww v (LENGTH (a.out v)) (DROP (LENGTH (a.out v)) (s.out v))
Proof
  ho_match_mp_tac hrun_right_ind >> rw[wsel_def] >> rename1 `mstep l s1 s2` >>
  `a.out v ≼ s1.out v` by metis_tac[hrun_msteps, msteps_mono] >>
  imp_res_tac IS_PREFIX_LENGTH >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[outs_def, upd, FILTER_APPEND] >>
  rename1 `s1.pos u = Vis (ExtCall «emit», x, []) k` >>
  Cases_on `u = v` >> gvs[outs_def, upd, FILTER_APPEND, DROP_APPEND, wsel_append, wsel_def] >>
  TRY (qmatch_goalsub_abbrev_tac `DROP n [x]` >>
       `n = 0` by fs[Abbr `n`] >> rw[wsel_def]) >>
  rw[]
QED

(* ---------- sliding a step to the front of a run ---------- *)

Theorem mstep_other:
  mstep l a (a1:'r sys) ∧ vat_of l ≠ c ⇒
  a1.pos c = a.pos c ∧ a1.out c = a.out c ∧ a1.hist c = a.hist c
Proof
  rw[mstep_cases] >> gvs[vat_of_def, upd]
QED

Theorem outs_comm:
  mstep l a (a1:'r sys) ∧ mstep l' a b ∧ mstep l' a1 b1 ∧ vat_of l ≠ vat_of l' ⇒
  outs ww l' a1 b1 = outs ww l' a b
Proof
  strip_tac >> Cases_on `l'` >> simp[outs_def] >> gvs[vat_of_def] >>
  drule_all mstep_other >> strip_tac >>
  qpat_x_assum `mstep (Emt _) a b` (strip_assume_tac o SRULE [mstep_cases]) >>
  qpat_x_assum `mstep (Emt _) a1 b1` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[upd]
QED

Theorem hrun_slide:
  ∀a h s. hrun ww a h (s:'r sys) ⇒
    ∀l a1 s2.
      mstep l a a1 ∧ mstep l s s2 ∧
      a.hist (vat_of l) = s.hist (vat_of l) ∧ a.out (vat_of l) = s.out (vat_of l) ⇒
      hrun ww a1 h s2
Proof
  simp[hrun_def] >>
  `∀x y. RTC (ostep ww) x y ⇒
     ∀l a1 s2.
       mstep l (FST x) a1 ∧ mstep l (FST y) s2 ∧
       (FST x).hist (vat_of l) = (FST y).hist (vat_of l) ∧
       (FST x).out (vat_of l) = (FST y).out (vat_of l) ⇒
       RTC (ostep ww) (a1, SND x) (s2, SND (y:'r sys # (word8 # num # word8 list) list))`
    suffices_by (rw[] >> first_x_assum drule >> simp[] >> metis_tac[]) >>
  ho_match_mp_tac RTC_STRONG_INDUCT >> conj_tac
  >- (rw[] >> `a1 = s2` by metis_tac[mstep_det] >> simp[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `ostep _ _ _` (strip_assume_tac o SRULE [ostep_def]) >>
  rename1 `mstep l' (FST x) (FST z)` >>
  `msteps (FST z) (FST y)` by metis_tac[ostep_msteps] >>
  `vat_of l' ≠ vat_of l ∧ (FST z).hist (vat_of l) = (FST y).hist (vat_of l) ∧
   (FST z).out (vat_of l) = (FST y).out (vat_of l)` by
    (irule slide_first >> gvs[msteps_def] >> metis_tac[]) >>
  `∃b1. mstep l' a1 b1 ∧ mstep l (FST z) b1` by metis_tac[mstep_comm] >>
  first_x_assum (qspecl_then [`l`,`b1`,`s2`] mp_tac) >> simp[] >> strip_tac >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `(b1, SND z)` >>
  simp[ostep_def] >> qexists_tac `l'` >> simp[] >>
  metis_tac[outs_comm]
QED

(* ---------- projecting a run onto a cut ---------- *)

Definition inK_def:
  inK (G:word8 -> word8 list list) (e:word8 # num # word8 list) ⇔
    FST (SND e) < LENGTH (G (FST e))
End

Definition outK_def:
  outK G e ⇔ ¬inK G e
End

Theorem filter_same_cut[local]:
  ∀h s1 c G' G.
  (∀v k x. MEM (v,k,x) h ⇒ k < LENGTH (s1.out v)) ∧
  (∀w. w ≠ c ⇒ G' w = G w) ∧ G' c = (s1:'r sys).out c ∧ G' c ≼ G c ⇒
  FILTER (inK G') h = FILTER (inK G) h ∧ FILTER (outK G') h = FILTER (outK G) h
Proof
  strip_tac >> rw[rich_listTheory.FILTER_EQ] >> PairCases_on `x` >>
  gvs[inK_def, outK_def] >>
  first_x_assum drule >> strip_tac >> Cases_on `x0 = c` >> gvs[] >>
  imp_res_tac IS_PREFIX_LENGTH >> simp[]
QED

Theorem outs_restore[local]:
  mstep l r1 (r:'r sys) ∧ mstep l s1 s2 ∧ r1.out (vat_of l) = s1.out (vat_of l) ∧
  r.out (vat_of l) ≼ s2.out (vat_of l) ⇒
  outs ww l r1 r = outs ww l s1 s2 ∧ EVERY (inK r.out) (outs ww l s1 s2)
Proof
  Cases_on `l` >> simp[outs_def, vat_of_def] >> strip_tac >>
  qpat_x_assum `mstep _ r1 r` (strip_assume_tac o SRULE [mstep_cases]) >>
  qpat_x_assum `mstep _ s1 s2` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[upd, IS_PREFIX_APPEND] >> rw[inK_def] >> gvs[]
QED

Theorem hrun_project:
  ∀a h s. hrun ww a h (s:'r sys) ⇒
    minv roots a ⇒
    ∀J G r.
      (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧
      sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
      hrun ww a (FILTER (inK G) h) r ∧ hrun ww r (FILTER (outK G) h) s
Proof
  ho_match_mp_tac hrun_right_ind >> conj_tac
  >- (
    rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    `J = a.hist ∧ G = a.out` by
      (simp[FUN_EQ_THM] >> metis_tac[sub_def, IS_PREFIX_ANTISYM]) >>
    `is_restore roots J G a` by (gvs[] >> irule capture_restore >> simp[]) >>
    `r = a` by metis_tac[is_restore_unique] >> simp[hrun_nil]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  rpt gen_tac >> strip_tac >> rename1 `mstep l s1 s2` >>
  `minv roots s1` by metis_tac[hrun_msteps, minv_steps] >>
  `∀v k x. MEM (v,k,x) h ⇒ v ≠ usr ∧ k < LENGTH (s1.out v)` by metis_tac[hrun_idx] >>
  `∀w. a.hist w ≼ s1.hist w ∧ a.out w ≼ s1.out w` by metis_tac[hrun_msteps, msteps_mono] >>
  Cases_on `sub J G s1`
  >- (
    first_x_assum (qspecl_then [`J`,`G`,`r`] mp_tac) >> simp[] >> strip_tac >>
    `∀e. MEM e (outs ww l s1 s2) ⇒ outK G e` by
      (rpt strip_tac >> drule_all mem_outs >> strip_tac >> gvs[outK_def, inK_def] >>
       `G v ≼ s1.out v` by fs[sub_def] >> imp_res_tac IS_PREFIX_LENGTH >> simp[]) >>
    `FILTER (inK G) (outs ww l s1 s2) = [] ∧
     FILTER (outK G) (outs ww l s1 s2) = outs ww l s1 s2` by
      (simp[FILTER_EQ_NIL, FILTER_EQ_ID, EVERY_MEM] >> gvs[outK_def]) >>
    simp[FILTER_APPEND] >> irule hrun_snoc >> simp[]) >>
  `∃J' G'. sub J' G' s1 ∧ local roots J' G' ∧ consistent J' G' ∧
           J' (vat_of l) = s1.hist (vat_of l) ∧ G' (vat_of l) = s1.out (vat_of l) ∧
           (∀w. w ≠ vat_of l ⇒ G' w = G w ∧ J' w = J w) ∧
           ∀r'. is_restore roots J' G' r' ⇒
                ∃r. mstep l r' r ∧ is_restore roots J G r` by
    (Cases_on `l` >> simp[vat_of_def]
     >- (drule_all peel_inj >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[])
     >- (drule_all peel_emt >> strip_tac >> qexistsl_tac [`J`,`G'`] >> simp[])
     >- (drule_all peel_dlv >> strip_tac >> qexistsl_tac [`J'`,`G`] >> simp[])) >>
  `∀w. a.hist w ≼ J' w ∧ a.out w ≼ G' w` by
    (gen_tac >> Cases_on `w = vat_of l` >> gvs[]) >>
  `∃r1. is_restore roots J' G' r1` by metis_tac[is_restore_exists] >>
  `∃r0. mstep l r1 r0 ∧ is_restore roots J G r0` by metis_tac[] >>
  `r0 = r` by metis_tac[is_restore_unique] >> gvs[] >>
  first_x_assum (qspecl_then [`J'`,`G'`,`r1`] mp_tac) >> simp[] >> strip_tac >>
  `r.out = G ∧ r1.out = G' ∧ r1.hist = J'` by metis_tac[is_restore_def] >>
  `G (vat_of l) ≼ s2.out (vat_of l)` by fs[sub_def] >>
  imp_res_tac mstep_mono >>
  `G' (vat_of l) ≼ G (vat_of l)` by gvs[] >>
  `FILTER (inK G') h = FILTER (inK G) h ∧ FILTER (outK G') h = FILTER (outK G) h` by
    (qspecl_then [`h`,`s1`,`vat_of l`,`G'`,`G`] mp_tac filter_same_cut >>
     impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> gvs[]) >> simp[]) >>
  `outs ww l r1 r = outs ww l s1 s2 ∧ EVERY (inK r.out) (outs ww l s1 s2)` by
    (irule outs_restore >> gvs[]) >>
  `FILTER (inK G) (outs ww l s1 s2) = outs ww l s1 s2 ∧
   FILTER (outK G) (outs ww l s1 s2) = []` by
    (gvs[FILTER_EQ_NIL, FILTER_EQ_ID, outK_def] >> gvs[EVERY_MEM]) >>
  simp[FILTER_APPEND] >> conj_tac
  >- (`hrun ww a (FILTER (inK G) h ++ outs ww l r1 r) r` by
        (irule hrun_snoc >> gvs[]) >> gvs[]) >>
  qspecl_then [`r1`,`FILTER (outK G) h`,`s1`] mp_tac hrun_slide >>
  impl_tac >- gvs[] >>
  disch_then (qspecl_then [`l`,`r`,`s2`] mp_tac) >> gvs[]
QED

(* ---------- part 2: guessed inputs ---------- *)

(* what the outside world sees of a step of the real system *)
Datatype:
  wobs = WIn (word8 list) | WOut word8 num (word8 list)
End

Definition ho_def:
  ho (v,k,x) = WOut v k x
End

Definition seen_def:
  seen ww (Inj m) (s:'r sys) (s2:'r sys) = [WIn m] ∧
  seen ww (Emt v) s s2 = MAP ho (outs ww (Emt v) s s2) ∧
  seen ww (Dlv v u i) s s2 = []
End

Definition wstep_def:
  wstep ww (x:'r sys # wobs list) y ⇔
    ∃l. mstep l (FST x) (FST y) ∧ SND y = SND x ++ seen ww l (FST x) (FST y)
End

(* orun ww a w s: a run of the real system from a to s in which the outside
   world saw w: its inputs and the world-addressed outputs, interleaved as
   they happened *)
Definition orun_def:
  orun ww a w (s:'r sys) ⇔ RTC (wstep ww) (a,[]) (s,w)
End

Theorem wstep_shift:
  ∀x y. RTC (wstep ww) x y ⇒
    ∃d. SND y = SND x ++ d ∧
        ∀h1. RTC (wstep ww) (FST x, h1) (FST (y:'r sys # wobs list), h1 ++ d)
Proof
  ho_match_mp_tac RTC_INDUCT >> conj_tac
  >- (rw[] >> qexists_tac `[]` >> simp[RTC_REFL]) >>
  qx_genl_tac [`p`,`q`,`z`] >> strip_tac >>
  qpat_x_assum `wstep _ _ _` (strip_assume_tac o SRULE [wstep_def]) >>
  qexists_tac `seen ww l (FST p) (FST q) ++ d` >> simp[] >>
  gen_tac >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `(FST q, h1 ++ seen ww l (FST p) (FST q))` >>
  conj_tac >- (simp[wstep_def] >> metis_tac[]) >>
  first_x_assum (qspec_then `h1 ++ seen ww l (FST p) (FST q)` mp_tac) >>
  simp[]
QED

Theorem wstep_msteps:
  ∀x y. RTC (wstep ww) x y ⇒ msteps (FST x) (FST (y:'r sys # wobs list))
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[msteps_def, RTC_REFL] >>
  gvs[wstep_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> metis_tac[]
QED

Theorem orun_snoc:
  orun ww a w s1 ∧ mstep l s1 (s2:'r sys) ⇒ orun ww a (w ++ seen ww l s1 s2) s2
Proof
  rw[orun_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >>
  qexists_tac `(s1,w)` >> simp[wstep_def] >> metis_tac[]
QED

Theorem orun_trans:
  orun ww a w1 b ∧ orun ww b w2 (c:'r sys) ⇒ orun ww a (w1 ++ w2) c
Proof
  rw[orun_def] >>
  qpat_x_assum `RTC _ (b,[]) _` (strip_assume_tac o MATCH_MP wstep_shift) >>
  gvs[] >> irule RTC_RTC >> qexists_tac `(b,w1)` >> simp[]
QED

Theorem orun_msteps:
  orun ww a w (s:'r sys) ⇒ msteps a s
Proof
  rw[orun_def] >> drule wstep_msteps >> simp[]
QED

Theorem orun_right_ind:
  ∀ww P.
    (∀a. P a [] a) ∧
    (∀a w s1 l s2. orun ww a w s1 ∧ P a w s1 ∧ mstep l s1 s2 ⇒
                   P a (w ++ seen ww l s1 s2) s2) ⇒
    ∀a w (s:'r sys). orun ww a w s ⇒ P a w s
Proof
  rpt gen_tac >> strip_tac >> simp[orun_def] >>
  `∀x y. RTC (wstep ww) x y ⇒ SND x = [] ⇒ P (FST x) (SND y) (FST (y:'r sys # wobs list))`
    suffices_by (rw[] >> first_x_assum drule >> simp[]) >>
  ho_match_mp_tac RTC_STRONG_INDUCT_RIGHT1 >> rw[] >>
  rename1 `wstep ww y z` >>
  PairCases_on `x` >> PairCases_on `y` >> PairCases_on `z` >> gvs[wstep_def] >>
  first_x_assum irule >> gvs[orun_def] >> metis_tac[]
QED

Definition ins_def:
  ins [] = [] ∧
  ins (WIn m :: w) = m :: ins w ∧
  ins (WOut v k x :: w) = ins w
End

Definition from_def:
  from v (WIn m) = F ∧
  from v (WOut u k x) = (u = v)
End

Theorem ins_append[simp]:
  ∀a b. ins (a ++ b) = ins a ++ ins b
Proof
  Induct >> simp[ins_def] >> Cases >> simp[ins_def]
QED

Theorem ins_map_ho[simp]:
  ∀h. ins (MAP ho h) = []
Proof
  Induct >> simp[ins_def] >> PairCases >> simp[ho_def, ins_def]
QED

Theorem filter_from_ho:
  ∀h. FILTER (from v) (MAP ho h) = MAP ho (FILTER (λe. FST e = v) h)
Proof
  Induct >> simp[] >> PairCases >> rw[ho_def, from_def]
QED

(* exactly once: the world has seen each world-addressed output of each vat
   once, in order, with its turn number, and every input, in order *)
Theorem orun_exact:
  ∀a w s. orun ww a w (s:'r sys) ⇒
    ins w = DROP (LENGTH (a.out usr)) (s.out usr) ∧
    ∀v. v ≠ usr ⇒
      FILTER (from v) w =
      MAP ho (wsel ww v (LENGTH (a.out v)) (DROP (LENGTH (a.out v)) (s.out v)))
Proof
  ho_match_mp_tac orun_right_ind >> rw[wsel_def, ins_def] >> rename1 `mstep l s1 s2` >>
  `∀v. a.out v ≼ s1.out v` by metis_tac[orun_msteps, msteps_mono] >>
  `∀v. LENGTH (a.out v) ≤ LENGTH (s1.out v)` by metis_tac[IS_PREFIX_LENGTH] >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[seen_def, outs_def, upd, FILTER_APPEND, DROP_APPEND, ins_def, from_def,
      filter_from_ho] >>
  rw[] >> gvs[wsel_append, wsel_def, ho_def, from_def] >>
  fs[DROP_APPEND, wsel_append] >>
  rpt (qmatch_goalsub_abbrev_tac `DROP nn [_]` >>
       `nn = 0` by (fs[Abbr `nn`] >> metis_tac[IS_PREFIX_LENGTH, SUB_EQ_0]) >>
       fs[wsel_def, ho_def]) >>
  `LENGTH (a.out v) ≤ LENGTH (s1.out v)` by simp[] >> simp[]
QED

(* a guess fits the real inputs R where the consumer reads it: the same
   destination and the same record *)
Definition fit1_def:
  fit1 R (g:word8 list) i ⇔
    i < LENGTH R ∧ dest (EL i R) = dest g ∧ rec_of usr i (EL i R) = rec_of usr i g
End

Definition fits_def:
  fits R (J:word8 -> (word8 # num) list) (G:word8 -> word8 list list) ⇔
    ∀v i. MEM (usr,i) (J v) ⇒ fit1 R (EL i (G usr)) i
End

(* t is a with the user spool replaced by the real inputs *)
Definition agree_def:
  agree R (a:'r sys) (t:'r sys) ⇔
    t.pos = a.pos ∧ t.hist = a.hist ∧ t.out = (usr =+ R) a.out
End

Theorem agree_unique:
  agree R a t1 ∧ agree R a (t2:'r sys) ⇒ t1 = t2
Proof
  rw[agree_def, sys_component_equality]
QED

Theorem fits_step:
  minv roots s1 ∧ mstep l s1 (s2:'r sys) ∧ fits R s2.hist s2.out ⇒
  fits R s1.hist s1.out
Proof
  rw[fits_def] >>
  `MEM (usr,i) (s2.hist v)` by
    (drule mstep_mono >> disch_then (qspec_then `v` strip_assume_tac) >>
     gvs[IS_PREFIX_APPEND]) >>
  `i < LENGTH (s1.out usr)` by (gvs[minv_def] >> res_tac) >>
  first_x_assum drule >>
  drule mstep_mono >> disch_then (qspec_then `usr` strip_assume_tac) >>
  gvs[IS_PREFIX_APPEND, EL_APPEND1]
QED

(* A run on guesses that fit, replayed on the real inputs: same outputs, and
   the injections disappear because the real inputs are already there. *)
Theorem respell:
  ∀a h s. hrun ww a h (s:'r sys) ⇒
    minv roots a ⇒ fits R s.hist s.out ⇒
    ∀t. agree R a t ⇒
      ∃t2. agree R s t2 ∧ orun ww t (MAP ho h) t2
Proof
  ho_match_mp_tac hrun_right_ind >> conj_tac
  >- (rw[] >> qexists_tac `t` >> simp[orun_def]) >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >> rename1 `mstep l s1 s2` >>
  `minv roots s1` by (imp_res_tac hrun_msteps >> imp_res_tac minv_steps) >>
  `fits R s1.hist s1.out` by (drule_all fits_step >> simp[]) >>
  `∃t1. agree R s1 t1 ∧ orun ww t (MAP ho h) t1` by
    (qpat_x_assum `minv roots a ⇒ _` mp_tac >> simp[] >> disch_then drule >> simp[]) >>
  Cases_on `l`
  >- ((* a guessed input: the real system does nothing *)
    qexists_tac `t1` >> simp[outs_def] >>
    qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
    gvs[agree_def] >> simp[FUN_EQ_THM, upd] >> rw[])
  >- ((* an emit: the same message *)
    rename1 `Emt v` >>
    qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
    gvs[] >>
    qexists_tac `t1 with <| pos := (v =+ k (INR [])) t1.pos;
                            out := (v =+ t1.out v ++ [x]) t1.out |>` >>
    `t1.pos v = s1.pos v ∧ t1.out v = s1.out v` by gvs[agree_def, upd] >>
    conj_tac >- (gvs[agree_def] >> simp[FUN_EQ_THM, upd] >> rw[] >> gvs[]) >>
    `MAP ho (outs ww (Emt v) s1
       (s1 with <| pos := (v =+ k (INR [])) s1.pos;
                   out := (v =+ s1.out v ++ [x]) s1.out |>)) =
     seen ww (Emt v) t1
       (t1 with <| pos := (v =+ k (INR [])) t1.pos;
                   out := (v =+ t1.out v ++ [x]) t1.out |>)` by
      simp[seen_def, outs_def, upd] >>
    simp[] >> irule orun_snoc >> simp[mstep_cases])
  >- ((* a delivery: the same message, read from the real inputs if it is one *)
    rename1 `Dlv v u i` >>
    `∃b k. s1.pos v = Vis (ExtCall «jget», [], b) k ∧ v ≠ usr ∧
           i < LENGTH (s1.out u) ∧ dest (EL i (s1.out u)) = v ∧
           (∀w. ¬MEM (u,i) (s1.hist w)) ∧
           s2 = s1 with <| pos := (v =+ k (INR (rec_of u i (EL i (s1.out u))))) s1.pos;
                          hist := (v =+ s1.hist v ++ [(u,i)]) s1.hist |>` by
      (qpat_x_assum `mstep _ _ _` mp_tac >> simp[mstep_cases] >> metis_tac[]) >>
    `u = usr ⇒ fit1 R (EL i (s1.out usr)) i` by
      (strip_tac >> qpat_x_assum `fits R s2.hist s2.out` (mp_tac o SRULE [fits_def]) >>
       disch_then (qspecl_then [`v`,`i`] mp_tac) >> impl_tac >- gvs[upd] >> gvs[]) >>
    `i < LENGTH (t1.out u) ∧ dest (EL i (t1.out u)) = v ∧
     rec_of u i (EL i (t1.out u)) = rec_of u i (EL i (s1.out u))` by
      (Cases_on `u = usr` >> gvs[agree_def, upd, fit1_def]) >>
    qexists_tac `t1 with <| pos := (v =+ k (INR (rec_of u i (EL i (s1.out u))))) t1.pos;
                            hist := (v =+ t1.hist v ++ [(u,i)]) t1.hist |>` >>
    conj_tac >- (gvs[agree_def] >> simp[FUN_EQ_THM, upd] >> rw[] >> gvs[]) >>
    simp[outs_def] >>
    `orun ww t (MAP ho h ++ seen ww (Dlv v u i) t1
        (t1 with <| pos := (v =+ k (INR (rec_of u i (EL i (s1.out u))))) t1.pos;
                    hist := (v =+ t1.hist v ++ [(u,i)]) t1.hist |>))
       (t1 with <| pos := (v =+ k (INR (rec_of u i (EL i (s1.out u))))) t1.pos;
                   hist := (v =+ t1.hist v ++ [(u,i)]) t1.hist |>)` suffices_by
      simp[seen_def] >>
    irule orun_snoc >> simp[mstep_cases] >>
    gvs[agree_def] >> qexistsl_tac [`b`,`k`] >> gvs[] >>
    `dest (EL i (t1.out u)) = v` by simp[] >> simp[])
QED

Theorem respell_at:
  ∀R a h s t. hrun ww a h (s:'r sys) ∧ minv roots a ∧ fits R s.hist s.out ∧ agree R a t ⇒
              ∃t2. agree R s t2 ∧ orun ww t (MAP ho h) t2
Proof
  metis_tac[respell]
QED

(* ---------- part 3: the fork machine ---------- *)

(* A branch: the state it was forked from (or last committed at), the
   world-addressed outputs it has made since, held back, in order, and where
   it is now.  Injections into a branch are guesses at future inputs. *)
Datatype:
  br = <| base : 'r sys; held : (word8 # num # word8 list) list; now : 'r sys |>
End

(* The machine: the trunk is the history that happened, on the real inputs;
   the world log is everything the outside world has seen. *)
Datatype:
  fk = <| trunk : 'r sys; brs : num -> 'r br option; world : wobs list |>
End

Definition finit_def:
  finit roots = <| trunk := minit roots; brs := K NONE; world := [] |> : 'r fk
End

Definition respelt_def:
  respelt R (r:'r sys) = r with out := (usr =+ R) r.out
End

(* The steps of the fork machine:
   fs_input        a real input arrives; the world has sent it.
   fs_run          the trunk runs on its own, only while nothing is being speculated.
   fs_fork         fork the trunk.
   fs_fork_branch  fork a branch.
   fs_spec         a branch takes a step; an injection is a guess; its outputs are held.
   fs_drop         discard a branch.
   fs_commit       enact a local consistent cut of branch n that contains its base and
                   whose guesses fit the inputs that really arrived: its held outputs
                   inside the cut are released, in order; the trunk becomes the cut on
                   the real inputs; branch n keeps the rest of its speculation; every
                   other branch is discarded. *)
Inductive fstep:
[fs_input:]
  (∀f m t.
     mstep (Inj m) f.trunk t ⇒
     fstep ww roots f (f with <| trunk := t; world := f.world ++ [WIn m] |>))
[fs_run:]
  (∀f l t.
     (∀m. l ≠ Inj m) ∧ (∀n. f.brs n = NONE) ∧ mstep l f.trunk t ⇒
     fstep ww roots f (f with <| trunk := t; world := f.world ++ seen ww l f.trunk t |>))
[fs_fork:]
  (∀f n.
     f.brs n = NONE ⇒
     fstep ww roots f
       (f with brs := (n =+ SOME <| base := f.trunk; held := []; now := f.trunk |>) f.brs))
[fs_fork_branch:]
  (∀f n m b.
     f.brs n = NONE ∧ f.brs m = SOME b ⇒
     fstep ww roots f (f with brs := (n =+ SOME b) f.brs))
[fs_spec:]
  (∀f n b l s2.
     f.brs n = SOME b ∧ mstep l b.now s2 ⇒
     fstep ww roots f
       (f with brs := (n =+ SOME (b with <| held := b.held ++ outs ww l b.now s2;
                                          now := s2 |>)) f.brs))
[fs_drop:]
  (∀f n. fstep ww roots f (f with brs := (n =+ NONE) f.brs))
[fs_commit:]
  (∀f n b J G rk.
     f.brs n = SOME b ∧
     (∀v. b.base.hist v ≼ J v ∧ b.base.out v ≼ G v) ∧
     sub J G b.now ∧ local roots J G ∧ consistent J G ∧
     fits (f.trunk.out usr) J G ∧ is_restore roots J G rk ⇒
     fstep ww roots f
       <| trunk := respelt (f.trunk.out usr) rk;
          brs := (λm. if m = n
                      then SOME <| base := rk; held := FILTER (outK G) b.held;
                                   now := b.now |>
                      else NONE);
          world := f.world ++ MAP ho (FILTER (inK G) b.held) |>)
End

Definition finv_def:
  finv ww roots (f:'r fk) ⇔
    orun ww (minit roots) f.world f.trunk ∧
    ∀n b. f.brs n = SOME b ⇒
      minv roots b.base ∧ hrun ww b.base b.held b.now ∧
      f.trunk = respelt (f.trunk.out usr) b.base ∧
      fits (f.trunk.out usr) b.base.hist b.base.out
End

Theorem agree_respelt:
  agree R a (respelt R a)
Proof
  simp[agree_def, respelt_def]
QED

Theorem orun_minv:
  orun ww (minit roots) w (s:'r sys) ⇒ minv roots s
Proof
  rw[] >> drule orun_msteps >> strip_tac >>
  irule reach_minv >> simp[reach_def]
QED

Theorem respelt_self:
  minv roots (s:'r sys) ⇒ respelt (s.out usr) s = s ∧ fits (s.out usr) s.hist s.out
Proof
  rw[respelt_def, sys_component_equality, FUN_EQ_THM, upd]
  >- rw[] >>
  rw[fits_def, fit1_def] >> gvs[minv_def] >> res_tac
QED

Theorem fits_grow:
  fits R J G ⇒ fits (R ++ [m]) J G
Proof
  rw[fits_def, fit1_def] >> res_tac >> simp[EL_APPEND1]
QED

Theorem respelt_grow:
  t = respelt R a ⇒ (t with out := (usr =+ t.out usr ++ [m]) t.out) = respelt (R ++ [m]) a
Proof
  rw[respelt_def, sys_component_equality, FUN_EQ_THM, upd] >> rw[]
QED

Theorem finv_input:
  finv ww roots (f:'r fk) ∧ mstep (Inj m) f.trunk t ⇒
  finv ww roots (f with <| trunk := t; world := f.world ++ [WIn m] |>)
Proof
  strip_tac >>
  `t = f.trunk with out := (usr =+ f.trunk.out usr ++ [m]) f.trunk.out` by gvs[mstep_cases] >>
  gvs[finv_def] >> conj_tac
  >- (`[WIn m] = seen ww (Inj m) f.trunk
                   (f.trunk with out := (usr =+ f.trunk.out usr ++ [m]) f.trunk.out)` by
        simp[seen_def] >>
      pop_assum SUBST1_TAC >> irule orun_snoc >> simp[mstep_cases]) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >> simp[upd] >>
  conj_tac >- (irule respelt_grow >> metis_tac[]) >>
  irule fits_grow >> simp[]
QED

Theorem finv_run:
  finv ww roots (f:'r fk) ∧ (∀n. f.brs n = NONE) ∧ mstep l f.trunk t ⇒
  finv ww roots (f with <| trunk := t; world := f.world ++ seen ww l f.trunk t |>)
Proof
  rw[finv_def] >> irule orun_snoc >> simp[]
QED

Theorem finv_fork:
  finv ww roots (f:'r fk) ⇒
  finv ww roots
    (f with brs := (n =+ SOME <| base := f.trunk; held := []; now := f.trunk |>) f.brs)
Proof
  rw[finv_def, upd] >> Cases_on `n = n'` >> gvs[hrun_nil] >>
  TRY (first_x_assum drule >> simp[] >> NO_TAC) >>
  `minv roots f.trunk` by metis_tac[orun_minv] >>
  metis_tac[respelt_self]
QED

Theorem finv_fork_branch:
  finv ww roots (f:'r fk) ∧ f.brs m = SOME b ⇒
  finv ww roots (f with brs := (n =+ SOME b) f.brs)
Proof
  rw[finv_def, upd] >> Cases_on `n = n'` >> gvs[] >> metis_tac[]
QED

Theorem finv_spec:
  finv ww roots (f:'r fk) ∧ f.brs n = SOME b ∧ mstep l b.now s2 ⇒
  finv ww roots
    (f with brs := (n =+ SOME (b with <| held := b.held ++ outs ww l b.now s2;
                                       now := s2 |>)) f.brs)
Proof
  rw[finv_def, upd] >> Cases_on `n = n'` >> gvs[] >>
  first_x_assum drule >> strip_tac >> simp[] >> irule hrun_snoc >> simp[]
QED

Theorem finv_drop:
  finv ww roots (f:'r fk) ⇒ finv ww roots (f with brs := (n =+ NONE) f.brs)
Proof
  rw[finv_def, upd] >> Cases_on `n = n'` >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem finv_commit:
  finv ww roots (f:'r fk) ∧ f.brs n = SOME b ∧
  (∀v. b.base.hist v ≼ J v ∧ b.base.out v ≼ G v) ∧
  sub J G b.now ∧ local roots J G ∧ consistent J G ∧
  fits (f.trunk.out usr) J G ∧ is_restore roots J G rk ⇒
  finv ww roots
    <| trunk := respelt (f.trunk.out usr) rk;
       brs := (λm. if m = n
                   then SOME <| base := rk; held := FILTER (outK G) b.held;
                                now := b.now |>
                   else NONE);
       world := f.world ++ MAP ho (FILTER (inK G) b.held) |>
Proof
  strip_tac >> gvs[finv_def] >>
  first_x_assum drule >> strip_tac >>
  qspecl_then [`b.base`,`b.held`,`b.now`] mp_tac hrun_project >> simp[] >>
  disch_then (qspecl_then [`J`,`G`,`rk`] mp_tac) >> simp[] >> strip_tac >>
  `minv roots rk` by (imp_res_tac hrun_msteps >> imp_res_tac minv_steps) >>
  `rk.hist = J ∧ rk.out = G` by metis_tac[is_restore_def] >>
  qspecl_then [`f.trunk.out usr`,`b.base`,`FILTER (inK G) b.held`,`rk`,`f.trunk`]
    mp_tac respell_at >>
  impl_tac >- (simp[] >> metis_tac[agree_respelt]) >>
  strip_tac >>
  `t2 = respelt (f.trunk.out usr) rk` by metis_tac[agree_unique, agree_respelt] >>
  gvs[] >> rpt conj_tac >>
  TRY (irule orun_trans >> metis_tac[] >> NO_TAC) >>
  TRY (simp[respelt_def, upd] >> NO_TAC) >>
  simp[respelt_def, upd] >> qpat_x_assum `fits _ rk.hist rk.out` ACCEPT_TAC
QED

Theorem fstep_finv:
  fstep ww roots f f2 ∧ finv ww roots (f:'r fk) ⇒ finv ww roots f2
Proof
  rw[fstep_cases] >>
  metis_tac[finv_input, finv_run, finv_fork, finv_fork_branch, finv_spec, finv_drop,
            finv_commit]
QED

Theorem finv_init:
  finv ww roots (finit roots : 'r fk)
Proof
  simp[finv_def, finit_def, orun_def]
QED

Theorem fsteps_finv:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ⇒ finv ww roots f
Proof
  `∀x y. RTC (fstep ww roots) x y ⇒ finv ww roots x ⇒ finv ww roots (y:'r fk)`
    suffices_by metis_tac[finv_init] >>
  ho_match_mp_tac RTC_INDUCT >> metis_tac[fstep_finv]
QED

(* ---------- the theorems about the fork machine ---------- *)

(* Whatever was forked, speculated, discarded and enacted, the outside world
   has seen exactly what it would have seen from one run of the system on
   the real inputs, interleaved as they happened, and the committed history
   is that run's state. *)
Theorem fork_refines:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ⇒
  reach roots f.trunk ∧ orun ww (minit roots) f.world f.trunk
Proof
  strip_tac >> drule fsteps_finv >> rw[finv_def] >>
  drule orun_msteps >> simp[reach_def]
QED

(* Exactly once: each world-addressed output of the committed history is in
   the world log once, in order, with its turn number; the inputs the world
   sent are the trunk's inputs. *)
Theorem fork_exact:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ⇒
  ins f.world = f.trunk.out usr ∧
  ∀v. v ≠ usr ⇒ FILTER (from v) f.world = MAP ho (wsel ww v 0 (f.trunk.out v))
Proof
  strip_tac >> drule fork_refines >> strip_tac >>
  drule orun_exact >> simp[minit_def]
QED

Theorem wsel_idx:
  ∀xs k. MEM (u,j,x) (wsel ww v k xs) ⇒ u = v ∧ k ≤ j ∧ j < k + LENGTH xs
Proof
  Induct >> rw[wsel_def] >> res_tac >> simp[]
QED

(* Held back: an output a branch is holding has a turn number the world has
   not seen from that vat, whatever message it carries. *)
Theorem fork_held_unseen:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ∧ f.brs n = SOME b ∧
  MEM (v,k,x) b.held ⇒
  ∀y. ¬MEM (WOut v k y) f.world
Proof
  rpt strip_tac >>
  `finv ww roots f` by metis_tac[fsteps_finv] >>
  `minv roots b.base ∧ hrun ww b.base b.held b.now ∧
   f.trunk = respelt (f.trunk.out usr) b.base` by (fs[finv_def] >> metis_tac[]) >>
  `v ≠ usr ∧ LENGTH (b.base.out v) ≤ k` by metis_tac[hrun_idx] >>
  `f.trunk.out v = b.base.out v` by
    (qpat_x_assum `f.trunk = _` (fn th => once_rewrite_tac[th]) >>
     simp[respelt_def, upd]) >>
  qpat_x_assum `f.trunk = _` kall_tac >>
  drule fork_exact >> strip_tac >>
  `MEM (WOut v k y) (MAP ho (wsel ww v 0 (f.trunk.out v)))` by
    (first_x_assum (qspec_then `v` mp_tac) >> simp[] >>
     disch_then (SUBST1_TAC o SYM) >> simp[MEM_FILTER, from_def]) >>
  gvs[MEM_MAP] >> PairCases_on `y'` >> gvs[ho_def] >>
  drule wsel_idx >> simp[]
QED

(* A branch whose guesses were all right can be enacted whole: its held
   outputs are all released. *)
Theorem fork_enact_whole:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ∧ f.brs n = SOME b ∧
  fits (f.trunk.out usr) b.now.hist b.now.out ⇒
  fstep ww roots f
    <| trunk := respelt (f.trunk.out usr) b.now;
       brs := (λm. if m = n then SOME <| base := b.now; held := []; now := b.now |> else NONE);
       world := f.world ++ MAP ho b.held |>
Proof
  strip_tac >>
  `finv ww roots f` by metis_tac[fsteps_finv] >>
  `minv roots b.base ∧ hrun ww b.base b.held b.now` by (fs[finv_def] >> metis_tac[]) >>
  `minv roots b.now` by (imp_res_tac hrun_msteps >> imp_res_tac minv_steps) >>
  `∀v k x. MEM (v,k,x) b.held ⇒ k < LENGTH (b.now.out v)` by metis_tac[hrun_idx] >>
  `FILTER (inK b.now.out) b.held = b.held` by
    (simp[FILTER_EQ_ID, EVERY_MEM, FORALL_PROD, inK_def] >> metis_tac[]) >>
  `FILTER (outK b.now.out) b.held = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM, FORALL_PROD, outK_def, inK_def] >> metis_tac[]) >>
  `∀v. b.base.hist v ≼ b.now.hist v ∧ b.base.out v ≼ b.now.out v` by
    metis_tac[hrun_msteps, msteps_mono] >>
  `is_restore roots b.now.hist b.now.out b.now` by metis_tac[capture_restore] >>
  `sub b.now.hist b.now.out b.now ∧ local roots b.now.hist b.now.out ∧
   consistent b.now.hist b.now.out` by
    (rw[sub_def, local_def, consistent_def] >> gvs[minv_def] >> metis_tac[]) >>
  `fstep ww roots f
     <| trunk := respelt (f.trunk.out usr) b.now;
        brs := (λm. if m = n then SOME <| base := b.now; held := FILTER (outK b.now.out) b.held;
                                          now := b.now |> else NONE);
        world := f.world ++ MAP ho (FILTER (inK b.now.out) b.held) |>` suffices_by
    (strip_tac >> gvs[]) >>
  irule fs_commit >> simp[] >> qexists_tac `b.now.hist` >> simp[]
QED
