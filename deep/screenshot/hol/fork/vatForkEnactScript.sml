(*
  What a branch that guessed partly wrong can still enact, and a request
  pending across a fork.

  enact_exact: for a local consistent cut of a branch state, its guesses fit
  the real inputs exactly when it consumes no bad message, where bad is the
  least set containing every consumed guess that does not fit and every
  output a vat made after consuming a bad message.  enact_join: two
  enactable cuts of one branch join to an enactable cut above both, so the
  enactable part of a branch has a greatest element.
  fork_reply_needs_release: a branch cannot enact, in any cut, the reply to
  a request it is still holding back, against a world that only answers
  requests it has seen.
*)
Theory vatForkEnact
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut vatFork
Libs
  preamble

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---------- part 4: what a mispredicting branch can still enact ---------- *)

(* A run of one vat, cut at any number of inputs. *)
Theorem mrun_split:
  ∀t J g t'. mrun (t:'r vtree) J g t' ⇒
    ∀J1 J2. J = J1 ++ J2 ⇒
      ∃g1 g2 t1. g = g1 ++ g2 ∧ mrun t J1 g1 t1 ∧ mrun t1 J2 g2 t'
Proof
  ho_match_mp_tac mrun_strongind >> rw[]
  >- (qexists_tac `t` >> simp[Once mrun_cases])
  >- (first_x_assum (qspecl_then [`J1`,`J2`] mp_tac) >> rw[] >>
      qexistsl_tac [`out::g1`,`g2`,`t1`] >> simp[] >> simp[Once mrun_cases]) >>
  Cases_on `J1` >> gvs[]
  >- (qexistsl_tac [`[]`,`g`,`Vis (ExtCall «jget», c, b) k`] >> simp[] >>
      simp[Once mrun_cases] >> simp[Once mrun_cases]) >>
  first_x_assum (qspecl_then [`t`,`J2`] mp_tac) >> rw[] >>
  qexistsl_tac [`g1`,`g2`,`t1`] >> simp[] >> simp[Once mrun_cases]
QED

(* The messages a branch must not enact, given the real inputs R:
   - a guessed input it consumed that does not fit R where it was read;
   - every output a vat made after consuming a bad message, i.e. an output
     that no point of the vat's run before that consumption has made.
   Message identities are (sender, index) for inputs and outputs alike. *)
Inductive bad:
[bad_guess:]
  (∀R roots (s:'r sys) v i.
     MEM (usr,i) (s.hist v) ∧ ¬fit1 R (EL i (s.out usr)) i ⇒
     bad R roots s (usr,i))
[bad_after:]
  (∀R roots (s:'r sys) v j k.
     j < LENGTH (s.hist v) ∧ bad R roots s (EL j (s.hist v)) ∧
     k < LENGTH (s.out v) ∧
     (∀g t. mrun (roots v) (recs s.out (TAKE j (s.hist v))) g t ⇒ LENGTH g ≤ k) ⇒
     bad R roots s (v,k))
End

(* a point of a vat's run with fewer inputs can be extended, on the vat's
   own later inputs, to a point with exactly j inputs and at least its outputs *)
Theorem extend_point:
  ∀tr sp hs osp pp jj gg t j.
  mrun (tr:'r vtree) (recs sp hs) osp pp ∧ jj ≼ hs ∧ gg ≼ osp ∧
  mrun tr (recs sp jj) gg t ∧ LENGTH jj ≤ j ⇒
  ∃g t1. mrun tr (recs sp (TAKE j hs)) g t1 ∧ LENGTH gg ≤ LENGTH g
Proof
  rpt strip_tac >>
  `∃X Y. hs = jj ++ X ∧ osp = gg ++ Y` by metis_tac[IS_PREFIX_APPEND] >>
  qpat_x_assum `hs = _` SUBST_ALL_TAC >> qpat_x_assum `osp = _` SUBST_ALL_TAC >>
  `recs sp (jj ++ X) = recs sp jj ++ recs sp X` by simp[recs_def] >>
  `mrun t (recs sp X) Y pp` by
    (qspecl_then [`tr`,`recs sp jj`,`gg`,`t`] mp_tac mrun_rest >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`recs sp X`,`Y`,`pp`] mp_tac) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  qabbrev_tac `n = j - LENGTH jj` >>
  `TAKE j (jj ++ X) = jj ++ TAKE n X` by
    (fs[Abbr `n`, TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `recs sp X = recs sp (TAKE n X) ++ recs sp (DROP n X)` by
    rewrite_tac[recs_def, GSYM MAP_APPEND, TAKE_DROP] >>
  qspecl_then [`t`,`recs sp X`,`Y`,`pp`] mp_tac mrun_split >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`recs sp (TAKE n X)`,`recs sp (DROP n X)`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexistsl_tac [`gg ++ g1`,`t1`] >> simp[] >>
  `recs sp (jj ++ TAKE n X) = recs sp jj ++ recs sp (TAKE n X)` by simp[recs_def] >>
  simp[] >> irule mrun_trans >> qexists_tac `t` >> simp[]
QED

(* Speculating with partly wrong guesses.  For a local consistent cut of a
   reachable branch state: its guesses fit the real inputs exactly when it
   consumes no bad message.  So what can be enacted is exactly what did not,
   transitively and across vats, read a wrong guess. *)
Theorem enact_exact:
  minv roots (s:'r sys) ∧ sub J G s ∧ local roots J G ∧ consistent J G ⇒
  (fits R J G ⇔ ∀v e. MEM e (J v) ⇒ ¬bad R roots s e)
Proof
  strip_tac >> eq_tac
  >- (
    strip_tac >>
    `∀R' roots' s' e. bad R' roots' s' e ⇒
       R' = R ∧ roots' = roots ∧ s' = s ⇒ ∀w. ¬MEM e (J w)` suffices_by
      (rpt strip_tac >> first_x_assum drule >> simp[] >> metis_tac[]) >>
    ho_match_mp_tac bad_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
    rpt (disch_then strip_assume_tac) >> gvs[]
    >- (
      rpt strip_tac >>
      `fit1 R (EL i (G usr)) i` by (fs[fits_def] >> res_tac) >>
      `i < LENGTH (G usr)` by (fs[consistent_def] >> res_tac) >>
      `G usr ≼ s.out usr` by fs[sub_def] >>
      `EL i (G usr) = EL i (s.out usr)` by gvs[IS_PREFIX_APPEND, EL_APPEND1] >>
      gvs[])
    >- (
      rpt strip_tac >>
      `k < LENGTH (G v)` by (fs[consistent_def] >> res_tac) >>
      `v ≠ usr` by (strip_tac >> gvs[minv_def]) >>
      `J v ≼ s.hist v ∧ G v ≼ s.out v` by fs[sub_def] >>
      `¬MEM (EL j (s.hist v)) (J v)` by metis_tac[] >>
      `LENGTH (J v) ≤ j` by
        (CCONTR_TAC >> gvs[NOT_LESS_EQUAL] >>
         `EL j (J v) = EL j (s.hist v)` by gvs[IS_PREFIX_APPEND, EL_APPEND1] >>
         metis_tac[MEM_EL]) >>
      `∃t. mrun (roots v) (recs G (J v)) (G v) t` by (fs[local_def] >> metis_tac[]) >>
      `recs G (J v) = recs s.out (J v)` by (irule sub_recs >> simp[]) >>
      `mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by fs[minv_def] >>
      qspecl_then [`roots v`,`s.out`,`s.hist v`,`s.out v`,`s.pos v`,`J v`,`G v`,`t`,`j`]
        mp_tac extend_point >>
      impl_tac >- gvs[] >> strip_tac >>
      first_x_assum drule >> simp[]))
  >- (
    rw[fits_def] >> CCONTR_TAC >>
    `i < LENGTH (G usr)` by (fs[consistent_def] >> res_tac) >>
    `G usr ≼ s.out usr` by fs[sub_def] >>
    `EL i (G usr) = EL i (s.out usr)` by gvs[IS_PREFIX_APPEND, EL_APPEND1] >>
    `J v ≼ s.hist v` by fs[sub_def] >>
    `MEM (usr,i) (s.hist v)` by metis_tac[IS_PREFIX_APPEND, MEM_APPEND] >>
    `bad R roots s (usr,i)` by (irule bad_guess >> gvs[] >> metis_tac[]) >>
    metis_tac[])
QED

(* Two enactable cuts of the same branch combine: per vat take the longer
   of the two points of its run.  So there is a greatest one. *)
Definition cjoin_def:
  cjoin (J1:word8 -> (word8 # num) list) (G1:word8 -> word8 list list) J2 G2 =
    ((λv. if J1 v ≼ J2 v ∧ G1 v ≼ G2 v then J2 v else J1 v),
     (λv. if J1 v ≼ J2 v ∧ G1 v ≼ G2 v then G2 v else G1 v))
End

Theorem prefix_len_eq:
  a ≼ b ∧ LENGTH b ≤ LENGTH a ⇒ a = b
Proof
  rw[] >> imp_res_tac IS_PREFIX_LENGTH >>
  `LENGTH a = LENGTH b` by simp[] >> metis_tac[IS_PREFIX_LENGTH_ANTI]
QED

Theorem recs_cmp[local]:
  a1 ≼ hs ∧ a2 ≼ hs ∧ recs sp a1 ≼ recs sp a2 ⇒ a1 ≼ a2
Proof
  strip_tac >>
  SUBGOAL_THEN ``a1 ≼ a2 ∨ a2 ≼ (a1:(word8 # num) list)`` ASSUME_TAC
  >- metis_tac[prefixes_is_prefix_total] >>
  SUBGOAL_THEN ``LENGTH (recs sp a1) ≤ LENGTH (recs sp a2)`` ASSUME_TAC
  >- (irule IS_PREFIX_LENGTH >> first_assum ACCEPT_TAC) >>
  fs[recs_length] >> metis_tac[prefix_len_eq]
QED

Theorem cmp_points[local]:
  mrun (tr:'r vtree) (recs sp a1) g1 t1 ∧ mrun tr (recs sp a2) g2 t2 ∧
  a1 ≼ hs ∧ a2 ≼ hs ∧ g1 ≼ os ∧ g2 ≼ os ⇒
  (a1 ≼ a2 ∧ g1 ≼ g2) ∨ (a2 ≼ a1 ∧ g2 ≼ g1)
Proof
  strip_tac >>
  SUBGOAL_THEN ``(recs sp a1 ≼ recs sp a2 ∨ recs sp a2 ≼ recs sp a1) ∧
                 (g1 ≼ g2 ∨ g2 ≼ (g1:word8 list list))`` ASSUME_TAC
  >- metis_tac[prefixes_is_prefix_total, recs_prefix] >>
  qspecl_then [`tr`,`recs sp a1`,`g1`,`t1`] mp_tac mrun_cmp >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`recs sp a2`,`g2`,`t2`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  metis_tac[recs_cmp]
QED

Theorem point_cmp:
  minv roots (s:'r sys) ∧ v ≠ usr ∧
  sub J1 G1 s ∧ local roots J1 G1 ∧ consistent J1 G1 ∧
  sub J2 G2 s ∧ local roots J2 G2 ∧ consistent J2 G2 ⇒
  (J1 v ≼ J2 v ∧ G1 v ≼ G2 v) ∨ (J2 v ≼ J1 v ∧ G2 v ≼ G1 v)
Proof
  strip_tac >>
  `∃t1. mrun (roots v) (recs s.out (J1 v)) (G1 v) t1` by
    (`recs G1 (J1 v) = recs s.out (J1 v)` by (irule sub_recs >> simp[]) >>
     fs[local_def] >> metis_tac[]) >>
  `∃t2. mrun (roots v) (recs s.out (J2 v)) (G2 v) t2` by
    (`recs G2 (J2 v) = recs s.out (J2 v)` by (irule sub_recs >> simp[]) >>
     fs[local_def] >> metis_tac[]) >>
  `J1 v ≼ s.hist v ∧ J2 v ≼ s.hist v ∧ G1 v ≼ s.out v ∧ G2 v ≼ s.out v` by
    fs[sub_def] >>
  irule cmp_points >> metis_tac[]
QED

Theorem prefix_el_lt[local]:
  a ≼ b ∧ i < LENGTH a ⇒ EL i a = EL i b
Proof
  rw[IS_PREFIX_APPEND] >> simp[EL_APPEND1]
QED

Theorem enact_join:
  minv roots (s:'r sys) ∧
  sub J1 G1 s ∧ local roots J1 G1 ∧ consistent J1 G1 ∧ fits R J1 G1 ∧
  sub J2 G2 s ∧ local roots J2 G2 ∧ consistent J2 G2 ∧ fits R J2 G2 ∧
  cjoin J1 G1 J2 G2 = (J,G) ⇒
  sub J G s ∧ local roots J G ∧ consistent J G ∧ fits R J G ∧
  (∀v. J1 v ≼ J v ∧ G1 v ≼ G v ∧ J2 v ≼ J v ∧ G2 v ≼ G v)
Proof
  strip_tac >>
  `∀v. v ≠ usr ⇒ (J1 v ≼ J2 v ∧ G1 v ≼ G2 v) ∨ (J2 v ≼ J1 v ∧ G2 v ≼ G1 v)` by
    metis_tac[point_cmp] >>
  `J1 usr = [] ∧ J2 usr = []` by metis_tac[local_def] >>
  `G1 usr ≼ s.out usr ∧ G2 usr ≼ s.out usr` by metis_tac[sub_def] >>
  SUBGOAL_THEN ``G1 usr ≼ G2 usr ∨ G2 usr ≼ (G1 usr : word8 list list)`` ASSUME_TAC
  >- metis_tac[prefixes_is_prefix_total] >>
  `∀v. (J1 v ≼ J2 v ∧ G1 v ≼ G2 v) ∨ (J2 v ≼ J1 v ∧ G2 v ≼ G1 v)` by
    (gen_tac >> Cases_on `v = usr` >> gvs[]) >>
  qpat_x_assum `G1 usr ≼ _ ∨ _` kall_tac >>
  qpat_x_assum `∀v. v ≠ usr ⇒ _` kall_tac >>
  `∀v. (J v = J2 v ∧ G v = G2 v ∨ J v = J1 v ∧ G v = G1 v) ∧
       J1 v ≼ J v ∧ G1 v ≼ G v ∧ J2 v ≼ J v ∧ G2 v ≼ G v` by
    (gen_tac >> gvs[cjoin_def] >> first_x_assum (qspec_then `v` strip_assume_tac) >>
     rw[] >> gvs[]) >>
  `sub J G s` by
    (rw[sub_def] >> first_x_assum (qspec_then `v` strip_assume_tac) >> fs[sub_def]) >>
  `consistent J G` by
    (rw[consistent_def] >>
     first_assum (qspec_then `v` strip_assume_tac) >>
     first_assum (qspec_then `u` strip_assume_tac) >>
     imp_res_tac IS_PREFIX_LENGTH >> gvs[] >>
     fs[consistent_def] >> res_tac >> simp[]) >>
  `local roots J G` by
    (rewrite_tac[local_def] >> conj_tac
     >- (first_assum (qspec_then `usr` strip_assume_tac) >> gvs[]) >>
     rpt strip_tac >>
     `recs G (J v) = recs s.out (J v)` by (irule sub_recs >> simp[]) >>
     first_assum (qspec_then `v` strip_assume_tac) >> gvs[]
     >- (`recs G2 (J2 v) = recs s.out (J2 v)` by (irule sub_recs >> simp[]) >>
         fs[local_def] >> metis_tac[])
     >- (`recs G1 (J1 v) = recs s.out (J1 v)` by (irule sub_recs >> simp[]) >>
         fs[local_def] >> metis_tac[])) >>
  `fits R J G` by
    (rewrite_tac[fits_def] >> rpt strip_tac >>
     first_assum (qspec_then `v` strip_assume_tac) >> gvs[]
     >- (`i < LENGTH (G2 usr)` by (fs[consistent_def] >> res_tac) >>
         `fit1 R (EL i (G2 usr)) i` by (fs[fits_def] >> res_tac) >>
         `EL i (G2 usr) = EL i (G usr)` by metis_tac[prefix_el_lt] >> gvs[])
     >- (`i < LENGTH (G1 usr)` by (fs[consistent_def] >> res_tac) >>
         `fit1 R (EL i (G1 usr)) i` by (fs[fits_def] >> res_tac) >>
         `EL i (G1 usr) = EL i (G usr)` by metis_tac[prefix_el_lt] >> gvs[])) >>
  simp[]
QED

(* ---------- part 5: a request pending across a fork ---------- *)

(* A request is a world-addressed output (v,k,x).  rq m = SOME (v,k) when
   the input m is the world's reply to request k of vat v.  The world is
   responsive when it replies only to requests it has seen. *)
Definition responsive_def:
  responsive rq (w:wobs list) ⇔
    ∀p m v k. p < LENGTH w ∧ EL p w = WIn m ∧ rq m = SOME (v,k) ⇒
              ∃q x. q < p ∧ EL q w = WOut v k x
End

(* which request a reply answers is read from the bytes its consumer reads *)
Definition reads_def:
  reads rq ⇔
    ∀i m m'. dest m = dest m' ∧ rec_of usr i m = rec_of usr i m' ⇒ rq m = rq m'
End

Theorem ins_mem:
  ∀w m. MEM m (ins w) ⇒ MEM (WIn m) w
Proof
  Induct >> simp[ins_def] >> Cases >> rw[ins_def] >> metis_tac[]
QED

(* A branch cannot enact the reply to a request it is still holding back:
   whatever cut of it is proposed, if the cut consumes an input whose guess
   answers a held request, the guess does not fit what really arrived.  The
   request has to be released first, by enacting a cut that stops before
   the reply, and the real reply consumed after. *)
Theorem fork_reply_needs_release:
  RTC (fstep ww roots) (finit roots) (f:'r fk) ∧ responsive rq f.world ∧ reads rq ∧
  f.brs n = SOME b ∧ MEM (v,k,x) b.held ∧
  MEM (usr,i) (J w) ∧ rq (EL i (G usr)) = SOME (v,k) ⇒
  ¬fits (f.trunk.out usr) J G
Proof
  rpt strip_tac >>
  `fit1 (f.trunk.out usr) (EL i (G usr)) i` by metis_tac[fits_def] >>
  gvs[fit1_def] >>
  `rq (EL i (f.trunk.out usr)) = SOME (v,k)` by metis_tac[reads_def] >>
  drule fork_exact >> strip_tac >>
  `MEM (EL i (f.trunk.out usr)) (ins f.world)` by metis_tac[MEM_EL] >>
  `MEM (WIn (EL i (f.trunk.out usr))) f.world` by metis_tac[ins_mem] >>
  `∃p. p < LENGTH f.world ∧ EL p f.world = WIn (EL i (f.trunk.out usr))` by
    metis_tac[MEM_EL] >>
  `∃q y. q < p ∧ EL q f.world = WOut v k y` by metis_tac[responsive_def] >>
  `MEM (WOut v k y) f.world` by (simp[MEM_EL] >> qexists_tac `q` >> simp[]) >>
  metis_tac[fork_held_unseen]
QED

(* The reply slot of a request pending at the fork is one input index i.
   In the committed history it is consumed at most once, by its addressee.
   Every branch forked after the reply arrived holds a copy of it and may
   consume it; a branch that consumed anything else there (its guess) has
   made that slot bad, and nothing it did after reading it can be enacted
   (enact_exact).  Only the enacted branch's consumption enters history. *)
Theorem slot_once:
  minv roots (s:'r sys) ∧ MEM (u,i) (s.hist v) ∧ MEM (u,i) (s.hist w) ⇒
  v = w ∧ ∀v'. MEM (u,i) (s.hist v') ⇒ v' = v
Proof
  rw[minv_def] >> metis_tac[]
QED
