(*
  Captures of the living display, taken while it runs.

  host_painted: any vat that hosts a turn function keeping the colour
  discipline (painted_turn) is painted in the sense of vatMarker, whatever
  else the function does.  living_painted: the CakeML program every vat of
  the living display runs keeps it, for every capture colour 1..255, because
  lturn sets its colour to the highest it has consumed and stamps every
  message with it (livingFrame.lturn_lcc, lturn_stamped).

  living_capture: on the system of vats running living_prog, a capture made
  by injecting markers and copying each vat's journal and spool one file at
  a time, while the vats keep running and the user keeps clicking, is local
  and consistent, and restores to a state of the system from which the
  state at the end of the copying is reachable.
*)
Theory livingShot
Ancestors
  itree itreeResidual ffi words mlstring vatNode vatHostTree vatSys vatCut
  vatMarker living livingFrame livingTrans livingProg
Libs
  preamble

(* ---------- the discipline for a hosted turn function ---------- *)

Definition painted_turn_def:
  painted_turn k (cs : 's -> num) (tf : 's -> mlstring -> 's # mlstring list)
               ini bt ⇔
    cs ini < k ∧ EVERY (λx. mcol (str_bytes x) < k) bt ∧
    ∀st r. rec_ok r ⇒
      (k ≤ cs (FST (tf st (rec_str r))) ⇔ k ≤ cs st ∨ k ≤ rcol r) ∧
      EVERY (λx. k ≤ mcol (str_bytes x) ⇔ k ≤ cs (FST (tf st (rec_str r))))
            (SND (tf st (rec_str r)))
End

(* what painted_turn says about one turn, in the two forms the proofs use *)
Theorem painted_turn_unc[local]:
  ∀st q. painted_turn k cs tf ini bt ∧ LENGTH q = 63 ∧ cs st < k ∧ rcol (1w::q) < k ⇒
    cs (FST (tf st (rec_str (1w::q)))) < k ∧
    EVERY (λx. mcol (str_bytes x) < k) (SND (tf st (rec_str (1w::q))))
Proof
  rpt gen_tac >> rw[painted_turn_def] >>
  first_x_assum (qspecl_then [`st`,`1w::q`] mp_tac) >> simp[rec_ok_def] >>
  rw[EVERY_MEM] >> gvs[NOT_LESS_EQUAL, EVERY_MEM] >>
  res_tac >> gvs[NOT_LESS_EQUAL]
QED

Theorem painted_turn_col[local]:
  ∀st q. painted_turn k cs tf ini bt ∧ LENGTH q = 63 ∧ (k ≤ cs st ∨ k ≤ rcol (1w::q)) ⇒
    k ≤ cs (FST (tf st (rec_str (1w::q)))) ∧
    EVERY (λx. k ≤ mcol (str_bytes x)) (SND (tf st (rec_str (1w::q))))
Proof
  rpt gen_tac >> rw[painted_turn_def] >>
  first_x_assum (qspecl_then [`st`,`1w::q`] mp_tac) >> simp[rec_ok_def] >>
  rw[EVERY_MEM] >> gvs[EVERY_MEM]
QED

Theorem host_coloured[local]:
  ∀t J g t'. mrun t J g t' ⇒
    ∀st xs. host_tree tf st xs (t:'r vtree) ∧ EVERY rec_ok J ∧
            painted_turn k cs tf ini bt ∧ k ≤ cs st ∧
            EVERY (λx. k ≤ mcol (str_bytes x)) xs ⇒
            EVERY (λm. k ≤ mcol m) g
Proof
  ho_match_mp_tac mrun_ind >> rpt conj_tac
  >- simp[]
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `host_tree _ _ _ (Vis _ _)`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      first_x_assum drule_all >> simp[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `host_tree _ _ _ (Vis _ _)`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      drule rec_ok_cons >> strip_tac >> gvs[] >>
      qspecl_then [`st`,`q`] mp_tac painted_turn_col >> simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`FST (tf st (rec_str (1w::q)))`,
                                  `SND (tf st (rec_str (1w::q)))`] mp_tac) >>
      simp[])
QED

Theorem host_uncoloured[local]:
  ∀t J g t'. mrun t J g t' ⇒
    ∀st xs. host_tree tf st xs (t:'r vtree) ∧ EVERY rec_ok J ∧
            painted_turn k cs tf ini bt ∧ cs st < k ∧
            EVERY (λx. mcol (str_bytes x) < k) xs ⇒
      (EVERY (λr. rcol r < k) J ⇒ EVERY (λm. mcol m < k) g) ∧
      (∀J1 r J2. J = J1 ++ r::J2 ∧ EVERY (λr. rcol r < k) J1 ∧ k ≤ rcol r ⇒
         ∃g1 g2 c b kk.
           g = g1 ++ g2 ∧ mrun t J1 g1 (Vis (ExtCall «jget», c, b) kk) ∧
           EVERY (λm. mcol m < k) g1 ∧ EVERY (λm. k ≤ mcol m) g2)
Proof
  ho_match_mp_tac mrun_strongind >> rpt conj_tac
  >- simp[]
  >- (
    rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    qpat_x_assum `host_tree _ _ _ (Vis _ _)`
      (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
    first_x_assum drule_all >> strip_tac >> simp[] >>
    rpt strip_tac >> gvs[] >>
    first_x_assum (qspecl_then [`J1`,`r`,`J2`] mp_tac) >> simp[] >> strip_tac >>
    qexistsl_tac [`str_bytes x::g1`,`g2`,`c`,`b`,`kk`] >> simp[] >>
    simp[Once mrun_cases])
  >- (
    rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    qpat_x_assum `host_tree _ _ _ (Vis _ _)`
      (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
    drule rec_ok_cons >> strip_tac >> gvs[] >>
    conj_tac
    >- (
      strip_tac >>
      qspecl_then [`st`,`q`] mp_tac painted_turn_unc >> simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`FST (tf st (rec_str (1w::q)))`,
                                  `SND (tf st (rec_str (1w::q)))`] mp_tac) >>
      simp[]) >>
    rpt strip_tac >>
    Cases_on `J1` >> gvs[]
    >- (
      qexistsl_tac [`[]`,`g`,`[]`,`b`,`k'`] >> simp[Once mrun_cases] >>
      qspecl_then [`st`,`q`] mp_tac painted_turn_col >> simp[] >> strip_tac >>
      irule host_coloured >>
      qexistsl_tac [`J`, `bt`, `cs`, `ini`, `FST (tf st (rec_str (1w::q)))`,
                    `k' (INR (1w::q))`, `t'`, `tf`,
                    `SND (tf st (rec_str (1w::q)))`] >>
      simp[]) >>
    qspecl_then [`st`,`q`] mp_tac painted_turn_unc >> simp[] >> strip_tac >>
    first_x_assum (qspecl_then [`FST (tf st (rec_str (1w::q)))`,
                                `SND (tf st (rec_str (1w::q)))`] mp_tac) >>
    simp[] >> strip_tac >>
    first_x_assum (qspecl_then [`t`,`r'`,`J2`] mp_tac) >> simp[] >> strip_tac >>
    simp[Once mrun_cases] >> metis_tac[])
QED

(* a hosted turn function with the discipline gives a painted vat *)
Theorem host_painted:
  painted_turn k cs tf ini bt ∧ host_tree tf ini bt (t:'r vtree) ⇒
  painted k t
Proof
  strip_tac >> simp[painted_def] >> rpt gen_tac >> strip_tac >>
  `cs ini < k ∧ EVERY (λx. mcol (str_bytes x) < k) bt` by fs[painted_turn_def] >>
  qspecl_then [`t`,`J`,`g`,`t'`] mp_tac host_uncoloured >> simp[] >>
  disch_then (qspecl_then [`ini`,`bt`] mp_tac) >> simp[]
QED

(* ---------- the living display keeps it ---------- *)

Theorem rec_str_nums[local]:
  MAP ORD (explode (rec_str r)) = MAP w2n r
Proof
  simp[rec_str_def, MAP_MAP_o, combinTheory.o_DEF, ORD_CHR, w2n_lt_256] >>
  irule MAP_CONG >> simp[]
QED

Theorem lturn_str_rec:
  lturn_str st (rec_str r) =
    (FST (lturn st (MAP w2n r)), MAP lbytes_str (SND (lturn st (MAP w2n r))))
Proof
  simp[lturn_str_def, rec_str_nums] >> pairarg_tac >> gvs[]
QED

Theorem lnth_map[local]:
  ∀l n. n < LENGTH l ⇒ lnth n (MAP f l) = f (EL n l)
Proof
  Induct >> rw[lnth_def] >> Cases_on `n` >> gvs[]
QED

Theorem rcol_lnth[local]:
  ∀r. 5 ≤ LENGTH r ⇒ rcol r = lnth 4 (MAP w2n r)
Proof
  Cases >> simp[] >> rename1 `a1::r1` >>
  Cases_on `r1` >> simp[] >> rename1 `a1::a2::r2` >>
  Cases_on `r2` >> simp[] >> rename1 `a1::a2::a3::r3` >>
  Cases_on `r3` >> simp[] >> rename1 `a1::a2::a3::a4::r4` >>
  Cases_on `r4` >> simp[rcol_def, lnth_def]
QED

Theorem mcol_stamped[local]:
  stamped cc m ⇒ mcol (str_bytes (lbytes_str m)) = MIN cc 255
Proof
  rw[stamped_def, lbytes_str_def, str_bytes_def, mcol_def, rcol_def, rec_of_def,
     cbyte_def] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, ORD_CHR] >>
  `MIN cc 255 MOD 256 = MIN cc 255` by (irule LESS_MOD >> simp[MIN_DEF]) >>
  simp[TAKE_APPEND, ORD_CHR] >>
  simp[MIN_DEF] >> rw[]
QED

Theorem living_painted_turn:
  0 < k ∧ k < 256 ⇒
  painted_turn k (λst. st.lcc) lturn_str linit_st lboot_str
Proof
  strip_tac >>
  simp[painted_turn_def, linit_st_def, linit_def, lboot_str_def] >>
  rpt gen_tac >> strip_tac >>
  `LENGTH r = 64` by gvs[rec_ok_def] >>
  simp[lturn_str_rec, lturn_lcc, GSYM rcol_lnth] >>
  TRY (conj_tac >- simp[MAX_DEF]) >>
  qspecl_then [`st`, `MAP w2n r`] mp_tac (Q.GENL [`st`,`r`] lturn_stamped) >>
  simp[lturn_lcc, GSYM rcol_lnth, EVERY_MAP, EVERY_MEM] >> rw[] >>
  res_tac >> drule mcol_stamped >> simp[MIN_DEF, MAX_DEF] >> rw[]
QED

Definition living_roots_def:
  living_roots = (λv:word8. itree_semantics living_prog)
End

Theorem living_painted:
  0 < k ∧ k < 256 ⇒ ∀v. painted k (living_roots v)
Proof
  rw[living_roots_def] >>
  `painted_turn k (λst. st.lcc) lturn_str linit_st lboot_str` by
    simp[living_painted_turn] >>
  metis_tac[host_painted, living_prog_host_tree]
QED

(* ---------- the capture theorem for the program that runs ---------- *)

(* The living display, running: s is a state of the system of vats that all
   run living_prog, the outside world has injected (among the clicks and
   ticks) one marker of colour k for each vat, and by the moment s every
   vat that is still to act has consumed a record of colour k.  Copying the
   journals H and spools Sp one file at a time at any moments between s and
   s2, while the vats keep running, and cutting each vat's journal before
   its first record of colour k and its spool before its first message of
   colour k, gives a local consistent cut, and its live restore is a state
   of the interface from which s2 is reachable. *)
Theorem living_capture:
  0 < k ∧ k < 256 ∧ reach living_roots s ∧ msteps s s2 ∧
  (∀v. s.hist v ≼ H v ∧ H v ≼ s2.hist v ∧ s.out v ≼ Sp v ∧ Sp v ≼ s2.out v) ∧
  (∀v. v ≠ usr ⇒
       seen k s.out (s.hist v) ∨ (s2.hist v = s.hist v ∧ s2.out v = s.out v)) ⇒
  sub (ccJ k s2.out H) (ccG k Sp) s2 ∧
  local living_roots (ccJ k s2.out H) (ccG k Sp) ∧
  consistent (ccJ k s2.out H) (ccG k Sp) ∧
  ∀r. is_restore living_roots (ccJ k s2.out H) (ccG k Sp) r ⇒
      reach living_roots r ∧ msteps r s2
Proof
  strip_tac >>
  `∀v. v ≠ usr ⇒ painted k (living_roots v)` by metis_tac[living_painted] >>
  mp_tac (ISPEC ``living_roots`` (Q.GEN `roots` marker_copy)) >> simp[] >>
  strip_tac >> rpt strip_tac >>
  mp_tac (ISPEC ``living_roots`` (Q.GEN `roots` marker_copy_restore)) >> simp[]
QED
