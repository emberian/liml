(*
  Taking a consistent cut of a system of vats while it runs.

  vatSys delivers messages in any order, so the marker protocol of Chandy
  and Lamport (a marker on each FIFO channel separates "before" from
  "after") does not give a cut here: a message sent after the sender's
  marker can be consumed before the receiver's.  What works without FIFO is
  colouring (Lai and Yang; Mattern): every message carries the colour of
  its sender, a vat's colour is the highest colour it has consumed, and the
  cut is "everything each vat did before it first consumed a message of the
  new colour".  The capture is started by the outside world injecting one
  message of colour k to each vat; nothing stops.

    rcol r, mcol m    the colour of a record (byte 4) and of a message
                      (byte 1: the byte the receiver reads as r[4])
    painted k t       the tree t keeps the discipline for colour k: on
                      uncoloured records it emits only uncoloured messages,
                      and once it has consumed its first record of colour
                      >= k everything it emits is coloured, while what it
                      emitted before is exactly what it emits up to the input
                      point after the uncoloured records
    ccJ, ccG          the cut read off the logs: each vat's history up to
                      its first coloured record, each vat's spool up to its
                      first coloured message, the outside world's spool
                      whole

  marker_cut:     in every reachable state of a system of painted vats,
                  the colour cut is local and consistent, so (marker_restore,
                  by vatCut.cut_reachable) it restores to a state of the
                  system from which the actual state is reachable.
  marker_copy:    the cut computed from copies of the journals and spools
                  taken one by one at different moments while the system
                  keeps running is the same cut, provided each vat had
                  consumed a coloured record before its files were copied
                  (or did nothing meanwhile); it restores to a state from
                  which the state at the end of the copying is reachable.

  Whether a vat is painted is a property of its program; deep/hol/living
  proves it for every vat that hosts a turn function with the discipline,
  and for the CakeML program of the living display.
*)
Theory vatMarker
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut
Libs
  preamble

(* ---------- colours ---------- *)

Definition rcol_def:
  rcol (r:word8 list) = case r of _::_::_::_::c::_ => w2n c | _ => 0
End

Definition mcol_def:
  mcol (m:word8 list) = rcol (rec_of 0w 0 m)
End

(* the colour a receiver reads is the sender's: it does not depend on who
   sent the message or at which index *)
Theorem rcol_rec_of:
  rcol (rec_of u i m) = mcol m
Proof
  simp[mcol_def, rcol_def, rec_of_def]
QED

(* the longest prefix of uncoloured items *)
Definition lead_def:
  lead P [] = [] ∧
  lead P (x::xs) = if P x then x :: lead P xs else []
End

Theorem lead_prefix:
  ∀l. lead P l ≼ l
Proof
  Induct >> rw[lead_def]
QED

Theorem lead_every:
  ∀l. EVERY P (lead P l)
Proof
  Induct >> rw[lead_def]
QED

Theorem lead_all:
  ∀l. EVERY P l ⇒ lead P l = l
Proof
  Induct >> rw[lead_def]
QED

Theorem lead_split:
  ∀l. ¬EVERY P l ⇒ ∃x rest. l = lead P l ++ x::rest ∧ ¬P x
Proof
  Induct >> rw[lead_def] >> gvs[] >> metis_tac[]
QED

Theorem lead_none:
  (∀x. MEM x l ⇒ ¬P x) ⇒ lead P l = []
Proof
  Cases_on `l` >> rw[lead_def] >> metis_tac[MEM]
QED

Theorem lead_append_every:
  ∀a b. EVERY P a ⇒ lead P (a ++ b) = a ++ lead P b
Proof
  Induct >> rw[lead_def]
QED

Theorem lead_append:
  EVERY P a ∧ (∀x. MEM x b ⇒ ¬P x) ⇒ lead P (a ++ b) = a
Proof
  rw[lead_append_every, lead_none]
QED

Theorem lead_ext:
  ∀a b. ¬EVERY P a ⇒ lead P (a ++ b) = lead P a
Proof
  Induct >> rw[lead_def]
QED

(* a list between the lead and the lead followed by items that all fail P *)
Theorem lead_tail:
  ∀P L X G. EVERY P L ∧ L ≼ X ∧ X ≼ L ++ G ∧ (∀x. MEM x G ⇒ ¬P x) ⇒ lead P X = L
Proof
  rpt gen_tac >> rw[IS_PREFIX_APPEND] >> gvs[lead_append_every] >> irule lead_none >>
  gvs[] >> metis_tac[MEM_APPEND]
QED

Theorem lead_take:
  ∀l. TAKE (LENGTH (lead P l)) l = lead P l
Proof
  Induct >> rw[lead_def]
QED

Theorem lead_mono:
  ∀a b. a ≼ b ⇒ lead P a ≼ lead P b
Proof
  Induct >> rw[lead_def] >> Cases_on `b` >> gvs[lead_def] >> rw[]
QED

(* ---------- the discipline ---------- *)

Definition painted_def:
  painted k (t:'r vtree) ⇔
    ∀J g t'. mrun t J g t' ∧ EVERY rec_ok J ⇒
      (EVERY (λr. rcol r < k) J ⇒ EVERY (λm. mcol m < k) g) ∧
      (∀J1 r J2. J = J1 ++ r::J2 ∧ EVERY (λr. rcol r < k) J1 ∧ k ≤ rcol r ⇒
         ∃g1 g2 c b kk.
           g = g1 ++ g2 ∧ mrun t J1 g1 (Vis (ExtCall «jget», c, b) kk) ∧
           EVERY (λm. mcol m < k) g1 ∧ EVERY (λm. k ≤ mcol m) g2)
End

(* a run that stopped at an input point has emitted everything any run on the
   same records emits before it asks for more *)
Theorem mrun_at_jget:
  ∀t J g t1. mrun t J g t1 ⇒
    ∀c b kk g2 t2.
      t1 = Vis (ExtCall «jget», c, b) kk ∧ mrun (t:'r vtree) J g2 t2 ⇒ g2 ≼ g
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  qpat_x_assum `mrun _ _ g2 _` mp_tac >> simp[Once mrun_cases] >> rw[] >>
  gvs[] >> metis_tac[]
QED

Theorem mrun_jget_unique:
  mrun t J g1 (Vis (ExtCall «jget», c1, b1) k1) ∧
  mrun (t:'r vtree) J g2 (Vis (ExtCall «jget», c2, b2) k2) ⇒ g1 = g2
Proof
  metis_tac[mrun_at_jget, IS_PREFIX_ANTISYM]
QED

(* ---------- the cut read off the logs ---------- *)

Definition ccJ_def:
  ccJ k (out:word8 -> word8 list list) (H:word8 -> (word8 # num) list) v =
    if v = usr then []
    else TAKE (LENGTH (lead (λr. rcol r < k) (recs out (H v)))) (H v)
End

Definition ccG_def:
  ccG k (Sp:word8 -> word8 list list) v =
    if v = usr then Sp usr else lead (λm. mcol m < k) (Sp v)
End

Theorem recs_rec_ok[local]:
  ∀ids. EVERY rec_ok (recs out ids)
Proof
  Induct >> simp[recs_def] >> Cases >> simp[rec_of_ok] >> gvs[recs_def]
QED

Theorem recs_take[local]:
  recs out (TAKE n ids) = TAKE n (recs out ids)
Proof
  simp[recs_def, MAP_TAKE]
QED

Theorem take_prefix[local]:
  TAKE n l ≼ l
Proof
  simp[IS_PREFIX_EQ_TAKE] >> Cases_on `n ≤ LENGTH l`
  >- (qexists_tac `n` >> simp[])
  >- (qexists_tac `LENGTH l` >> simp[TAKE_LENGTH_TOO_LONG])
QED

(* the records of a vat's part of the cut are the uncoloured lead of its
   records *)
Theorem recs_ccJ:
  v ≠ usr ⇒ recs out (ccJ k out H v) = lead (λr. rcol r < k) (recs out (H v))
Proof
  rw[ccJ_def, recs_take, lead_take]
QED

Theorem mem_recs[local]:
  MEM (u,i) ids ⇒ MEM (rec_of u i (EL i (out u))) (recs out ids)
Proof
  rw[recs_def, MEM_MAP] >> qexists_tac `(u,i)` >> simp[]
QED

Theorem recs_append[local]:
  recs out (a ++ b) = recs out a ++ recs out b
Proof
  simp[recs_def]
QED

(* what a painted vat of a reachable state has done, split at its first
   coloured record *)
Theorem painted_split:
  ∀roots s v k. minv roots s ∧ v ≠ usr ∧ painted k (roots v) ⇒
  (EVERY (λr. rcol r < k) (recs s.out (s.hist v)) ∧ EVERY (λm. mcol m < k) (s.out v)) ∨
  (∃g2 c b kk.
     s.out v = lead (λm. mcol m < k) (s.out v) ++ g2 ∧ EVERY (λm. k ≤ mcol m) g2 ∧
     mrun (roots v) (lead (λr. rcol r < k) (recs s.out (s.hist v)))
       (lead (λm. mcol m < k) (s.out v)) (Vis (ExtCall «jget», c, b) kk))
Proof
  rpt gen_tac >> strip_tac >>
  `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by fs[minv_def] >>
  `EVERY rec_ok (recs s.out (s.hist v))` by simp[recs_rec_ok] >>
  Cases_on `EVERY (λr. rcol r < k) (recs s.out (s.hist v))`
  >- (disj1_tac >> fs[painted_def] >> metis_tac[]) >>
  disj2_tac >>
  drule lead_split >> strip_tac >>
  qpat_x_assum `painted _ _` (mp_tac o SRULE [painted_def]) >>
  disch_then drule_all >> strip_tac >>
  first_x_assum (qspecl_then [`lead (λr. rcol r < k) (recs s.out (s.hist v))`,
                              `x`,`rest`] mp_tac) >>
  impl_tac >- (simp[lead_every] >> fs[]) >>
  strip_tac >>
  `lead (λm. mcol m < k) (s.out v) = g1` by
    (asm_rewrite_tac[] >> irule lead_append >> fs[EVERY_MEM] >> rw[] >>
     res_tac >> simp[]) >>
  qexistsl_tac [`g2`,`c`,`b`,`kk`] >> fs[]
QED

(* an uncoloured message lies inside its sender's lead *)
Theorem uncoloured_in_lead:
  minv roots s ∧ u ≠ usr ∧ painted k (roots u) ∧ i < LENGTH (s.out u) ∧
  mcol (EL i (s.out u)) < k ⇒
  i < LENGTH (lead (λm. mcol m < k) (s.out u))
Proof
  strip_tac >> drule_all painted_split >> strip_tac
  >- fs[lead_all] >>
  CCONTR_TAC >> fs[NOT_LESS] >>
  qabbrev_tac `L = lead (λm. mcol m < k) (s.out u)` >>
  `LENGTH (s.out u) = LENGTH L + LENGTH g2` by
    (qpat_x_assum `s.out u = _` (fn th => simp[Once th])) >>
  `EL i (s.out u) = EL (i - LENGTH L) g2` by
    (qpat_x_assum `s.out u = _` (fn th => simp[Once th]) >> simp[EL_APPEND2]) >>
  `k ≤ mcol (EL (i - LENGTH L) g2)` by fs[EVERY_EL] >>
  fs[]
QED

(* ---------- the cut theorem ---------- *)

Theorem marker_consistent:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ minv roots s ⇒
  consistent (ccJ k s.out s.hist) (ccG k s.out)
Proof
  rw[consistent_def] >>
  `v ≠ usr` by (strip_tac >> fs[ccJ_def]) >>
  `ccJ k s.out s.hist v ≼ s.hist v` by simp[ccJ_def, take_prefix] >>
  `MEM (u,i) (s.hist v)` by metis_tac[IS_PREFIX_MEM] >>
  `i < LENGTH (s.out u)` by (fs[minv_def] >> metis_tac[]) >>
  `EVERY (λr. rcol r < k) (recs s.out (ccJ k s.out s.hist v))` by
    simp[recs_ccJ, lead_every] >>
  `MEM (rec_of u i (EL i (s.out u))) (recs s.out (ccJ k s.out s.hist v))` by
    metis_tac[mem_recs] >>
  `mcol (EL i (s.out u)) < k` by (fs[EVERY_MEM] >> res_tac >> fs[rcol_rec_of]) >>
  Cases_on `u = usr` >> gvs[ccG_def] >>
  irule uncoloured_in_lead >> simp[] >> metis_tac[]
QED

Theorem marker_cut:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ reach roots s ⇒
  sub (ccJ k s.out s.hist) (ccG k s.out) s ∧
  local roots (ccJ k s.out s.hist) (ccG k s.out) ∧
  consistent (ccJ k s.out s.hist) (ccG k s.out)
Proof
  strip_tac >> drule reach_minv >> strip_tac >>
  `consistent (ccJ k s.out s.hist) (ccG k s.out)` by metis_tac[marker_consistent] >>
  `sub (ccJ k s.out s.hist) (ccG k s.out) s` by
    (rw[sub_def] >> Cases_on `v = usr` >>
     simp[ccJ_def, ccG_def, take_prefix, lead_prefix]) >>
  simp[local_def] >> conj_tac >- simp[ccJ_def] >>
  rpt strip_tac >>
  `recs (ccG k s.out) (ccJ k s.out s.hist v) = recs s.out (ccJ k s.out s.hist v)` by
    metis_tac[sub_recs] >>
  pop_assum SUBST1_TAC >> simp[recs_ccJ, ccG_def] >>
  `painted k (roots v)` by metis_tac[] >>
  drule_all painted_split >> strip_tac
  >- (fs[lead_all, minv_def] >> metis_tac[]) >>
  metis_tac[]
QED

(* A capture by colours, taken while the system runs, restores to a state of
   the system from which the state it was taken from is reachable. *)
Theorem marker_restore:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ reach roots s ∧
  is_restore roots (ccJ k s.out s.hist) (ccG k s.out) r ⇒
  reach roots r ∧ msteps r s
Proof
  strip_tac >> drule_all marker_cut >> strip_tac >>
  metis_tac[cut_reachable]
QED

(* ---------- copies taken one file at a time ---------- *)

(* v has consumed a record of colour k or more *)
Definition seen_def:
  seen k out ids ⇔ ¬EVERY (λr. rcol r < k) (recs out ids)
End

Theorem recs_grow[local]:
  minv roots s ∧ msteps s s2 ⇒ recs s2.out (s.hist v) = recs s.out (s.hist v)
Proof
  strip_tac >> irule recs_ext >> rw[] >>
  `i < LENGTH (s.out u)` by (fs[minv_def] >> metis_tac[]) >>
  `s.out u ≼ s2.out u` by metis_tac[msteps_mono] >>
  fs[IS_PREFIX_APPEND] >> simp[EL_APPEND1]
QED

Theorem ccJ_copy[local]:
  minv roots s ∧ msteps s s2 ∧ v ≠ usr ∧ s.hist v ≼ H v ∧ H v ≼ s2.hist v ∧
  (seen k s.out (s.hist v) ∨ s2.hist v = s.hist v) ⇒
  ccJ k s2.out H v = ccJ k s.out s.hist v
Proof
  strip_tac >> simp[ccJ_def]
  >- (
    `∃X. H v = s.hist v ++ X` by fs[IS_PREFIX_APPEND] >>
    `recs s2.out (H v) = recs s.out (s.hist v) ++ recs s2.out X` by
      (asm_rewrite_tac[recs_append] >> metis_tac[recs_grow]) >>
    `lead (λr. rcol r < k) (recs s2.out (H v)) =
     lead (λr. rcol r < k) (recs s.out (s.hist v))` by
      (pop_assum SUBST1_TAC >> irule lead_ext >> fs[seen_def]) >>
    pop_assum SUBST1_TAC >>
    `LENGTH (lead (λr. rcol r < k) (recs s.out (s.hist v))) ≤ LENGTH (s.hist v)` by
      metis_tac[lead_prefix, IS_PREFIX_LENGTH, recs_length] >>
    asm_rewrite_tac[] >> simp[TAKE_APPEND1])
  >- (`H v = s.hist v` by metis_tac[IS_PREFIX_ANTISYM] >> simp[] >>
      metis_tac[recs_grow])
QED

Theorem painted_split_seen[local]:
  ∀roots s v k. minv roots s ∧ v ≠ usr ∧ painted k (roots v) ∧
  ¬EVERY (λr. rcol r < k) (recs s.out (s.hist v)) ⇒
  ∃g2 c b kk.
     s.out v = lead (λm. mcol m < k) (s.out v) ++ g2 ∧ EVERY (λm. k ≤ mcol m) g2 ∧
     mrun (roots v) (lead (λr. rcol r < k) (recs s.out (s.hist v)))
       (lead (λm. mcol m < k) (s.out v)) (Vis (ExtCall «jget», c, b) kk)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`roots`,`s`,`v`,`k`] mp_tac painted_split >> simp[] >>
  strip_tac >> metis_tac[]
QED

Theorem ccG_copy[local]:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ minv roots s ∧ msteps s s2 ∧
  v ≠ usr ∧ s.out v ≼ Sp v ∧ Sp v ≼ s2.out v ∧
  (seen k s.out (s.hist v) ∨ s2.out v = s.out v) ⇒
  ccG k Sp v = ccG k s.out v
Proof
  strip_tac >> simp[ccG_def]
  >- (
    `painted k (roots v)` by metis_tac[] >>
    `minv roots s2` by metis_tac[minv_steps] >>
    `¬EVERY (λr. rcol r < k) (recs s.out (s.hist v))` by fs[seen_def] >>
    `∃X. s2.hist v = s.hist v ++ X` by metis_tac[msteps_mono, IS_PREFIX_APPEND] >>
    `recs s2.out (s2.hist v) = recs s.out (s.hist v) ++ recs s2.out X` by
      (asm_rewrite_tac[recs_append] >> metis_tac[recs_grow]) >>
    `¬EVERY (λr. rcol r < k) (recs s2.out (s2.hist v))` by
      (qpat_assum `recs s2.out (s2.hist v) = _` (fn th => rewrite_tac[th, EVERY_APPEND]) >>
       metis_tac[]) >>
    `lead (λr. rcol r < k) (recs s2.out (s2.hist v)) =
     lead (λr. rcol r < k) (recs s.out (s.hist v))` by
      (qpat_assum `recs s2.out (s2.hist v) = _` (fn th => rewrite_tac[th]) >>
       irule lead_ext >> metis_tac[]) >>
    qspecl_then [`roots`,`s`,`v`,`k`] mp_tac painted_split_seen >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
    qspecl_then [`roots`,`s2`,`v`,`k`] mp_tac painted_split_seen >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
    rename1 `s2.out v = lead _ (s2.out v) ++ g3` >>
    `lead (λm. mcol m < k) (s2.out v) = lead (λm. mcol m < k) (s.out v)` by
      (qpat_x_assum `mrun _ (lead _ (recs s2.out _)) _ _` mp_tac >>
       qpat_assum `lead _ (recs s2.out _) = _` (fn th => rewrite_tac[th]) >>
       strip_tac >> imp_res_tac mrun_jget_unique >> simp[]) >>
    `s2.out v = lead (λm. mcol m < k) (s.out v) ++ g3` by metis_tac[] >>
    irule lead_tail >> simp[lead_every] >>
    conj_tac >- metis_tac[lead_prefix, IS_PREFIX_TRANS] >>
    qexists_tac `g3` >> conj_tac
    >- (fs[EVERY_MEM] >> rw[] >> res_tac >> simp[])
    >- metis_tac[])
  >- (`Sp v = s.out v` by metis_tac[IS_PREFIX_ANTISYM] >> simp[])
QED

Theorem marker_copy:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ reach roots s ∧ msteps s s2 ∧
  (∀v. s.hist v ≼ H v ∧ H v ≼ s2.hist v ∧ s.out v ≼ Sp v ∧ Sp v ≼ s2.out v) ∧
  (∀v. v ≠ usr ⇒
       seen k s.out (s.hist v) ∨ (s2.hist v = s.hist v ∧ s2.out v = s.out v)) ⇒
  (∀v. v ≠ usr ⇒
       ccJ k s2.out H v = ccJ k s.out s.hist v ∧ ccG k Sp v = ccG k s.out v) ∧
  sub (ccJ k s2.out H) (ccG k Sp) s2 ∧
  local roots (ccJ k s2.out H) (ccG k Sp) ∧
  consistent (ccJ k s2.out H) (ccG k Sp)
Proof
  strip_tac >> drule reach_minv >> strip_tac >>
  drule_all marker_cut >> strip_tac >>
  `∀v. v ≠ usr ⇒ ccJ k s2.out H v = ccJ k s.out s.hist v` by
    (rpt strip_tac >> irule ccJ_copy >> metis_tac[]) >>
  `∀v. v ≠ usr ⇒ ccG k Sp v = ccG k s.out v` by
    (rpt strip_tac >> irule ccG_copy >> metis_tac[]) >>
  simp[] >>
  `ccJ k s2.out H = ccJ k s.out s.hist` by
    (simp[FUN_EQ_THM] >> gen_tac >> Cases_on `x = usr` >> simp[ccJ_def]) >>
  pop_assum SUBST1_TAC >>
  `∀v. ccJ k s.out s.hist v ≼ s.hist v` by
    (gen_tac >> Cases_on `v = usr` >> simp[ccJ_def, take_prefix]) >>
  `consistent (ccJ k s.out s.hist) (ccG k Sp)` by
    (fs[consistent_def] >> rw[] >> res_tac >>
     Cases_on `u = usr` >> fs[ccG_def] >>
     metis_tac[IS_PREFIX_LENGTH, LESS_LESS_EQ_TRANS]) >>
  simp[] >> conj_tac
  >- (rw[sub_def]
      >- metis_tac[msteps_mono, IS_PREFIX_TRANS]
      >- (Cases_on `v = usr` >> simp[ccG_def] >>
          metis_tac[lead_prefix, msteps_mono, IS_PREFIX_TRANS])) >>
  simp[local_def] >> conj_tac >- simp[ccJ_def] >>
  rpt strip_tac >>
  `recs (ccG k Sp) (ccJ k s.out s.hist v) = recs (ccG k s.out) (ccJ k s.out s.hist v)` by
    (irule recs_ext >> rpt strip_tac >>
     `i < LENGTH (ccG k s.out u)` by metis_tac[consistent_def] >>
     Cases_on `u = usr`
     >- (fs[ccG_def] >>
         `∃l. Sp usr = s.out usr ++ l` by metis_tac[IS_PREFIX_APPEND] >>
         pop_assum strip_assume_tac >> simp[EL_APPEND1])
     >- (`ccG k Sp u = ccG k s.out u` by metis_tac[] >> simp[])) >>
  pop_assum SUBST1_TAC >> fs[local_def]
QED

Theorem marker_copy_restore:
  (∀v. v ≠ usr ⇒ painted k (roots v)) ∧ reach roots s ∧ msteps s s2 ∧
  (∀v. s.hist v ≼ H v ∧ H v ≼ s2.hist v ∧ s.out v ≼ Sp v ∧ Sp v ≼ s2.out v) ∧
  (∀v. v ≠ usr ⇒
       seen k s.out (s.hist v) ∨ (s2.hist v = s.hist v ∧ s2.out v = s.out v)) ∧
  is_restore roots (ccJ k s2.out H) (ccG k Sp) r ⇒
  reach roots r ∧ msteps r s2
Proof
  strip_tac >>
  `sub (ccJ k s2.out H) (ccG k Sp) s2 ∧ local roots (ccJ k s2.out H) (ccG k Sp) ∧
   consistent (ccJ k s2.out H) (ccG k Sp)` by metis_tac[marker_copy] >>
  `reach roots s2` by (fs[reach_def, msteps_def] >> metis_tac[RTC_TRANS]) >>
  metis_tac[cut_reachable]
QED
