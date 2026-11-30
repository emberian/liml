(*
  What the living display's turn function does, proved about the HOL
  function that the CakeML program hosts (livingProg).

    lturn_stamped      every message a vat emits carries the colour it has
                       after the turn, and that colour is the highest it has
                       consumed (lturn_lcc): the discipline the marker
                       protocol needs (deep/screenshot/hol/sys/vatMarker)
*)
Theory livingFrame
Ancestors
  arithmetic list rich_list pair option alist interactionNet liveState display living
Libs
  dep_rewrite

(* ---------- every message carries the vat's colour ---------- *)

Definition stamped_def:
  stamped cc (m:num list) ⇔ ∃d rest. m = d :: cbyte cc :: rest
End

Theorem lmsg_stamped[simp]:
  stamped cc (lmsg cc d kind args)
Proof
  simp[stamped_def, lmsg_def]
QED

Theorem lroute_stamped:
  EVERY (stamped cc) (lroute cc cp kind i x y arg)
Proof
  rw[lroute_def] >> rpt CASE_TAC >> rw[]
QED

Theorem lhandle_stamped:
  EVERY (stamped cc) (SND (lhandle cc cp ev))
Proof
  Cases_on `ev` >> rw[lhandle_def] >> rpt CASE_TAC >> simp[lroute_stamped]
QED

Theorem lsteps_stamped:
  ∀evs cp. EVERY (stamped cc) (SND (lsteps cc cp evs))
Proof
  Induct >> rw[lsteps_def] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[lhandle_stamped, SND]
QED

Theorem lfeed_stamped:
  ∀bs cp. EVERY (stamped cc) (SND (lfeed cc cp bs))
Proof
  Induct >> rw[lfeed_def] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[lsteps_stamped, SND]
QED

Theorem cturn_stamped:
  EVERY (stamped cc) (SND (cturn cc cp snd kind args))
Proof
  rw[cturn_def, crewire_def] >> rpt CASE_TAC >> simp[lfeed_stamped, lroute_stamped]
QED

Theorem cscreen_stamped:
  EVERY (stamped cc) (cscreen cc old new)
Proof
  rw[cscreen_def, stamped_def]
QED

Theorem cconfig_stamped:
  EVERY (stamped cc) (SND (cconfig cc cp))
Proof
  simp[cconfig_def, wired_def, lroute_stamped]
QED

Theorem rupd_stamped:
  EVERY (stamped cc) (SND (rupd cc r body))
Proof
  simp[rupd_def]
QED

Theorem rturn_stamped:
  EVERY (stamped cc) (SND (rturn cc r snd kind args))
Proof
  rw[rturn_def] >> rpt CASE_TAC >> rw[] >> rpt (pairarg_tac >> gvs[]) >>
  TRY (conj_tac >- simp[EVERY_MAP, EVERY_MEM, FORALL_PROD] >>
       metis_tac[rupd_stamped, SND] >> NO_TAC) >>
  metis_tac[rupd_stamped, SND]
QED

Theorem lturn_lcc:
  (FST (lturn st r)).lcc = MAX st.lcc (lnth 4 r)
Proof
  rw[lturn_def, lconfig_def] >> rpt (pairarg_tac >> gvs[])
QED

(* every message a vat emits in a turn carries the colour it has after the turn *)
Theorem lturn_stamped:
  EVERY (stamped (FST (lturn st r)).lcc) (SND (lturn st r))
Proof
  simp[lturn_lcc] >>
  rw[lturn_def, lconfig_def, pairTheory.UNCURRY, cconfig_stamped, cturn_stamped,
     rturn_stamped, cscreen_stamped] >>
  simp[stamped_def]
QED

(* ---------- the frame is the composition of the worker's board ---------- *)

Definition cinv_def:
  cinv cp ⇔
    cp.cframe = compose cp.cwd cp.cht (scene_of cp) ∧
    ALL_DISTINCT (MAP (λg. g.gid) cp.geoms)
End

Theorem scene_of_fields[simp]:
  scene_of (cp with cframe := f) = scene_of cp ∧
  scene_of (cp with cfocus := a) = scene_of cp ∧
  scene_of (cp with ccapture := a) = scene_of cp ∧
  scene_of (cp with cdrag := d) = scene_of cp ∧
  scene_of (cp with cparse := p) = scene_of cp ∧
  scene_of (cp with cclock := n) = scene_of cp
Proof
  simp[scene_of_def]
QED

Theorem reframe_cinv:
  cinv cp ∧ cp2.cwd = cp.cwd ∧ cp2.cht = cp.cht ∧
  ALL_DISTINCT (MAP (λg. g.gid) cp2.geoms) ⇒ cinv (reframe cp cp2)
Proof
  rw[cinv_def, reframe_def, redraw_compose]
QED

Theorem reframe_fields[simp]:
  (reframe cp cp2).cwd = cp2.cwd ∧ (reframe cp cp2).cht = cp2.cht ∧
  (reframe cp cp2).geoms = cp2.geoms ∧ (reframe cp cp2).wsb = cp2.wsb ∧
  (reframe cp cp2).cfocus = cp2.cfocus ∧ (reframe cp cp2).cparse = cp2.cparse
Proof
  simp[reframe_def]
QED

Theorem wcall_cinv:
  cinv cp ⇒ cinv (wcall cp xs)
Proof
  rw[wcall_def] >> irule reframe_cinv >> gvs[cinv_def]
QED

Theorem wcall_fields[simp]:
  (wcall cp xs).cwd = cp.cwd ∧ (wcall cp xs).cht = cp.cht ∧
  (wcall cp xs).geoms = cp.geoms ∧ (wcall cp xs).wsb = FST (ws_step F cp.wsb xs) ∧
  (wcall cp xs).cfocus = cp.cfocus ∧ (wcall cp xs).cparse = cp.cparse
Proof
  simp[wcall_def]
QED

Theorem cinv_fields[simp]:
  (cinv (cp with cfocus := a) ⇔ cinv cp) ∧
  (cinv (cp with ccapture := a) ⇔ cinv cp) ∧
  (cinv (cp with cdrag := d) ⇔ cinv cp) ∧
  (cinv (cp with cparse := p) ⇔ cinv cp) ∧
  (cinv (cp with <| cfocus := a; ccapture := a'; cdrag := d |>) ⇔ cinv cp) ∧
  (cinv (cp with <| cfocus := a; ccapture := a' |>) ⇔ cinv cp)
Proof
  simp[cinv_def, scene_of_def]
QED

Theorem distinct_map_filter[local]:
  ∀l. ALL_DISTINCT (MAP f l) ⇒ ALL_DISTINCT (MAP f (FILTER P l))
Proof
  Induct >> rw[] >> gvs[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem find_g_some:
  ∀gs g. find_g i gs = SOME g ⇒ MEM g gs ∧ g.gid = i
Proof
  Induct >> rw[find_g_def] >> metis_tac[]
QED

Theorem find_g_none:
  ∀gs. find_g i gs = NONE ⇔ ¬∃g. MEM g gs ∧ g.gid = i
Proof
  Induct >> rw[find_g_def] >> metis_tac[]
QED

Theorem graise_distinct:
  ALL_DISTINCT (MAP (λg. g.gid) gs) ⇒ ALL_DISTINCT (MAP (λg. g.gid) (graise i n gs))
Proof
  rw[graise_def] >> CASE_TAC >> simp[] >>
  drule find_g_some >> strip_tac >>
  simp[distinct_map_filter, MEM_MAP, MEM_FILTER]
QED

Theorem gmove_gids[simp]:
  MAP (λg. g.gid) (gmove i x y gs) = MAP (λg. g.gid) gs
Proof
  simp[gmove_def, MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> rw[]
QED

Theorem grant_all_cinv:
  ∀ps cp. cinv cp ⇒ cinv (FOLDL (λc p. wcall c [5; p; 1]) cp ps) ∧
          (FOLDL (λc p. wcall c [5; p; 1]) cp ps).cwd = cp.cwd ∧
          (FOLDL (λc p. wcall c [5; p; 1]) cp ps).cht = cp.cht ∧
          (FOLDL (λc p. wcall c [5; p; 1]) cp ps).cparse = cp.cparse
Proof
  Induct >> rw[] >> first_x_assum (qspec_then `wcall cp [5; h; 1]` mp_tac) >>
  simp[wcall_cinv]
QED

Theorem lhandle_cinv:
  cinv cp ⇒ cinv (FST (lhandle cc cp ev)) ∧ (FST (lhandle cc cp ev)).cwd = cp.cwd ∧
            (FST (lhandle cc cp ev)).cht = cp.cht
Proof
  strip_tac >> Cases_on `ev` >> rw[lhandle_def] >> rpt CASE_TAC >>
  gvs[grant_all_def, grant_all_cinv, wcall_cinv] >>
  TRY (irule reframe_cinv >> gvs[cinv_def, graise_distinct] >> NO_TAC) >>
  metis_tac[grant_all_cinv]
QED

Theorem lsteps_cinv:
  ∀evs cp. cinv cp ⇒ cinv (FST (lsteps cc cp evs)) ∧
                     (FST (lsteps cc cp evs)).cwd = cp.cwd ∧
                     (FST (lsteps cc cp evs)).cht = cp.cht
Proof
  Induct >> rw[lsteps_def] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[lhandle_cinv, FST]
QED

Theorem lfeed_cinv:
  ∀bs cp. cinv cp ⇒ cinv (FST (lfeed cc cp bs)) ∧
                    (FST (lfeed cc cp bs)).cwd = cp.cwd ∧
                    (FST (lfeed cc cp bs)).cht = cp.cht
Proof
  Induct >> simp[lfeed_def, pairTheory.UNCURRY] >> rpt gen_tac >> strip_tac >>
  qspecl_then [`SND (tty_feed cp.cparse h)`,
               `cp with cparse := FST (tty_feed cp.cparse h)`] mp_tac lsteps_cinv >>
  simp[] >> strip_tac >> first_x_assum drule >> simp[]
QED

Theorem cturn_cinv:
  cinv cp ⇒ cinv (FST (cturn cc cp snd kind args)) ∧
            (FST (cturn cc cp snd kind args)).cwd = cp.cwd ∧
            (FST (cturn cc cp snd kind args)).cht = cp.cht
Proof
  strip_tac >> rw[cturn_def, cupdate_def, crewire_def] >> rpt CASE_TAC >>
  gvs[wcall_cinv, lfeed_cinv]
QED

Theorem foldl_wcall_cinv:
  ∀calls cp. cinv cp ⇒ cinv (FOLDL wcall cp calls) ∧
                       (FOLDL wcall cp calls).cwd = cp.cwd ∧
                       (FOLDL wcall cp calls).cht = cp.cht
Proof
  Induct >> rw[] >> metis_tac[wcall_cinv, wcall_fields]
QED

Theorem cinit_cinv:
  cinv cinit
Proof
  simp[cinv_def, cinit_def, scene_of_def, ws_init_def] >> EVAL_TAC
QED

Theorem lturn_cinv:
  cinv st.lcp ⇒ cinv (FST (lturn st r)).lcp ∧
                (FST (lturn st r)).lcp.cwd = st.lcp.cwd ∧
                (FST (lturn st r)).lcp.cht = st.lcp.cht
Proof
  strip_tac >> rw[lturn_def, lconfig_def, cconfig_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  metis_tac[foldl_wcall_cinv, cturn_cinv, FST]
QED

Theorem lturns_cinv:
  ∀J st. cinv st.lcp ⇒ cinv (lturns st J).lcp ∧ (lturns st J).lcp.cwd = st.lcp.cwd ∧
                       (lturns st J).lcp.cht = st.lcp.cht
Proof
  Induct >> rw[lturns_def] >> metis_tac[lturn_cinv]
QED

(* After any journal, the frame the compositor holds (which is what the
   terminal shows, what the next turn patches and what a press is hit-tested
   against) is the painter's composition of the surfaces as the worker's
   board has them: each surface shows the last view the worker admitted for
   its slot. *)
Theorem living_frame:
  (lturns linit J).lcp.cframe =
    compose 80 24 (scene_of (lturns linit J).lcp) ∧
  ALL_DISTINCT (MAP (λg. g.gid) (lturns linit J).lcp.geoms)
Proof
  `cinv linit.lcp` by simp[linit_def, cinit_cinv] >>
  drule lturns_cinv >> disch_then (qspec_then `J` strip_assume_tac) >>
  gvs[cinv_def, linit_def, cinit_def]
QED

(* ---------- routing state is the worker's, changed only by its step ---------- *)

Theorem ws_exec_append:
  ∀a w. ws_exec lax w (a ++ b) = ws_exec lax (ws_exec lax w a) b
Proof
  Induct >> simp[ws_exec_def]
QED

(* w' is what the worker reaches from w on some sequence of requests *)
Definition wtrace_def:
  wtrace (w:ws) w' ⇔ ∃calls. w' = ws_exec F w calls
End

Theorem wtrace_refl[simp]:
  wtrace w w
Proof
  simp[wtrace_def] >> qexists_tac `[]` >> simp[ws_exec_def]
QED

Theorem wtrace_trans:
  wtrace a b ∧ wtrace b c ⇒ wtrace a c
Proof
  rw[wtrace_def] >> qexists_tac `calls ++ calls'` >> simp[ws_exec_append]
QED

Theorem wtrace_step[simp]:
  wtrace w (FST (ws_step F w xs))
Proof
  simp[wtrace_def] >> qexists_tac `[xs]` >> simp[ws_exec_def]
QED

Theorem wcall_wtrace:
  wtrace cp.wsb (wcall cp xs).wsb
Proof
  simp[wtrace_def] >> qexists_tac `[xs]` >> simp[ws_exec_def]
QED

Theorem foldl_wcall_wtrace:
  ∀calls cp. wtrace cp.wsb (FOLDL wcall cp calls).wsb
Proof
  Induct >> rw[] >> metis_tac[wcall_wtrace, wtrace_trans]
QED

Theorem grant_all_wtrace:
  ∀ps cp. wtrace cp.wsb (FOLDL (λc p. wcall c [5; p; 1]) cp ps).wsb
Proof
  Induct >> rw[] >> metis_tac[wcall_wtrace, wtrace_trans]
QED

Theorem lhandle_wtrace:
  wtrace cp.wsb (FST (lhandle cc cp ev)).wsb
Proof
  Cases_on `ev` >> rw[lhandle_def] >> rpt CASE_TAC >>
  simp[wcall_wtrace, grant_all_def, grant_all_wtrace, reframe_def]
QED

Theorem lsteps_wtrace:
  ∀evs cp. wtrace cp.wsb (FST (lsteps cc cp evs)).wsb
Proof
  Induct >> rw[lsteps_def] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[lhandle_wtrace, wtrace_trans, FST]
QED

Theorem lfeed_wtrace:
  ∀bs cp. wtrace cp.wsb (FST (lfeed cc cp bs)).wsb
Proof
  Induct >> simp[lfeed_def, pairTheory.UNCURRY] >> rpt gen_tac >>
  qspecl_then [`SND (tty_feed cp.cparse h)`, `cp with cparse := FST (tty_feed cp.cparse h)`]
    mp_tac lsteps_wtrace >> simp[] >> strip_tac >>
  metis_tac[wtrace_trans]
QED

Theorem cturn_wtrace:
  wtrace cp.wsb (FST (cturn cc cp snd kind args)).wsb
Proof
  rw[cturn_def, cupdate_def, crewire_def] >> rpt CASE_TAC >>
  simp[wcall_wtrace, lfeed_wtrace]
QED

Theorem lturn_wtrace:
  wtrace st.lcp.wsb (FST (lturn st r)).lcp.wsb
Proof
  rw[lturn_def, lconfig_def, cconfig_def] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[foldl_wcall_wtrace, cturn_wtrace, FST]
QED

Theorem lturns_wtrace:
  ∀J st. wtrace st.lcp.wsb (lturns st J).lcp.wsb
Proof
  Induct >> rw[lturns_def] >> metis_tac[lturn_wtrace, wtrace_trans]
QED

(* The routing board of the running display is a state of the worker: after
   any journal it is ws_exec F of some request sequence from the worker's
   initial state, so every theorem of hol/liveState about ws_exec applies to
   it. *)
Theorem living_board_is_worker:
  ∃calls. (lturns linit J).lcp.wsb = ws_exec F ws_init calls
Proof
  qspecl_then [`J`,`linit`] mp_tac lturns_wtrace >>
  simp[wtrace_def, linit_def, cinit_def]
QED

(* ---------- a replaced route never reappears on the screen ---------- *)

Theorem diff_row_same[local]:
  ∀a py px. diff_row py px a a = []
Proof
  Induct >> simp[diff_row_def]
QED

Theorem diff_rows_same[local]:
  ∀a py. diff_rows py a a = []
Proof
  Induct >> simp[diff_rows_def, diff_row_same]
QED

Theorem cscreen_same[simp]:
  cscreen cc fr fr = []
Proof
  simp[cscreen_def, diff_rows_same]
QED

Theorem reframe_same[simp]:
  reframe cp cp = cp
Proof
  simp[reframe_def, redraw_same, livingTheory.comp_component_equality]
QED

(* After the compositor's board has been through a rebinding of surface i
   (the worker's request 1 on slot (0,i)) and any requests after it, an
   update for surface i that carries an epoch from before the rebinding,
   from any sender, changes nothing the compositor holds and sends nothing:
   the board, the frame and the screen stay as they are.  This is
   wire_replaced_route_never_reappears read at the running display. *)
Theorem living_rewired_refused:
  e ≤ (board_of w.wnet (0,i)).iepoch ∧
  wtrace (FST (ws_step F w [1; 0; i; o'; h; q])) st.lcp.wsb ∧ st.lrole = 1 ⇒
  (FST (lturn st (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest))).lcp = st.lcp ∧
  SND (lturn st (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest)) = []
Proof
  strip_tac >>
  `ws_step F st.lcp.wsb
     (2::p::0::i::e::b::cur_of c0 c1 c2::1::0::1::TAKE n rest) =
   (st.lcp.wsb, [1; 0])` by
    (`∃later. st.lcp.wsb = ws_exec F (FST (ws_step F w [1; 0; i; o'; h; q])) later` by
       metis_tac[wtrace_def] >>
     irule wire_replaced_route_never_reappears >> metis_tac[]) >>
  simp[lturn_def, lnth_def, cturn_def, cupdate_def, wcall_def] >>
  `st.lcp with wsb := st.lcp.wsb = st.lcp` by
    simp[livingTheory.comp_component_equality] >>
  simp[]
QED

(* The same, for a run: whatever journal J the display consumed after the
   turn whose board change was the rebinding. *)
Theorem living_rewired_refused_run:
  e ≤ (board_of w.wnet (0,i)).iepoch ∧
  st1.lcp.wsb = FST (ws_step F w [1; 0; i; o'; h; q]) ∧ (lturns st1 J).lrole = 1 ⇒
  (FST (lturn (lturns st1 J) (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest))).lcp =
    (lturns st1 J).lcp ∧
  SND (lturn (lturns st1 J) (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest)) = []
Proof
  strip_tac >> irule living_rewired_refused >> simp[] >>
  qexistsl_tac [`h`,`o'`,`q`,`w`] >> simp[] >>
  metis_tac[lturns_wtrace]
QED

(* An update from a resident whose name the worker has revoked changes
   nothing and sends nothing. *)
Theorem living_revoked_refused:
  ¬granted st.lcp.wsb p ∧ st.lrole = 1 ∧ p ≠ 255 ⇒
  (FST (lturn st (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest))).lcp = st.lcp ∧
  SND (lturn st (t::p::i0::i1::c::2::i::e::b::c0::c1::c2::n::rest)) = []
Proof
  strip_tac >>
  `ws_step F st.lcp.wsb
     (2::p::0::i::e::b::cur_of c0 c1 c2::1::0::1::TAKE n rest) =
   (st.lcp.wsb, [1; 0])` by
    gvs[ws_step_def, ws_mail_def, iadmits_def, granted_def] >>
  simp[lturn_def, lnth_def, cturn_def, cupdate_def, wcall_def] >>
  `st.lcp with wsb := st.lcp.wsb = st.lcp` by
    simp[livingTheory.comp_component_equality] >>
  simp[]
QED

(* ---------- a press reaches the peer the worker names ---------- *)

Theorem surf_of_sid[simp]:
  (surf_of net g).sid = g.gid
Proof
  simp[surf_of_def]
QED

(* A press (not the move button) inside the screen is sent to vat r exactly
   when r is, at that moment, the worker's peer for the slot of the surface
   whose cell is visible there, r is granted, and r is not the compositor. *)
Theorem living_press:
  cinv cp ∧ x < cp.cwd ∧ y < cp.cht ∧ b ≠ 2 ⇒
  (MEM r (MAP HD (SND (lhandle cc cp (Press b x y)))) ⇔
   ∃s c. visible (scene_of cp) (x,y) s c ∧
         (board_of cp.wsb.wnet (0,s.sid)).ipeer = SOME r ∧ r ≠ 1 ∧ granted cp.wsb r)
Proof
  strip_tac >>
  `pix cp.cframe (x,y) = top_at (scene_of cp) (x,y)` by (
    gvs[cinv_def] >>
    `wf cp.cwd cp.cht (compose cp.cwd cp.cht (scene_of cp))` by simp[wf_compose] >>
    drule_all pix_EL >> simp[compose_top]) >>
  simp[lhandle_def] >>
  Cases_on `top_at (scene_of cp) (x,y)` >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `top_at (scene_of cp) (x,y) = SOME (s.sid,c)` by metis_tac[top_visible] >>
      gvs[]) >>
  rename1 `_ = SOME ic` >> PairCases_on `ic` >> gvs[] >>
  `∃s. visible (scene_of cp) (x,y) s (ic1,ic2) ∧ s.sid = ic0` by metis_tac[top_visible] >>
  `∃g'. find_g ic0 cp.geoms = SOME g'` by
    (`∃g. MEM g cp.geoms ∧ s = surf_of cp.wsb.wnet g` by
       (drule visible_MEM >> simp[scene_of_def, MEM_MAP] >> metis_tac[]) >>
     Cases_on `find_g ic0 cp.geoms` >> gvs[find_g_none] >> metis_tac[surf_of_sid]) >>
  simp[lroute_def, lmsg_def] >>
  Cases_on `(board_of cp.wsb.wnet (0,ic0)).ipeer` >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `s' = s` by metis_tac[visible_unique] >> gvs[]) >>
  IF_CASES_TAC >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `s' = s` by metis_tac[visible_unique] >> gvs[]) >>
  eq_tac >> rw[]
  >- (qexistsl_tac [`s`,`(ic1,ic2)`] >> gvs[])
  >- (`s' = s` by metis_tac[visible_unique] >> gvs[])
QED

(* ---------- a revoked resident stays revoked until ctrl-G ---------- *)

(* A record that cannot grant: anything but terminal bytes from the outside
   world that contain ctrl-G (7) among the bytes the record carries. *)
Definition no_grant_def:
  no_grant (r : num list) ⇔
    ∀n bytes. lnth 1 r = 255 ∧ lnth 5 r = 1 ∧ DROP 6 r = n::bytes ⇒
              ¬MEM 7 (TAKE n bytes)
End

Theorem ws_step_keeps_revoked:
  ¬granted w p ∧ (HD xs = 1 ∨ HD xs = 2 ∨ ∃r. xs = [5; r; 0]) ⇒
  ¬granted (FST (ws_step F w xs)) p
Proof
  rw[] >> gvs[]
  >- (Cases_on `xs` >> gvs[ws_step_def, ws_bind_def, granted_def] >>
      rpt CASE_TAC >> gvs[])
  >- (Cases_on `xs` >> gvs[ws_step_def, ws_mail_def, granted_def] >>
      rpt CASE_TAC >> gvs[])
  >- (gvs[ws_step_def, ws_law_def, granted_def, law_of_aset,
          combinTheory.APPLY_UPDATE_THM] >>
      rw[] >> Cases_on `law_of w.wlaw p` >> simp[regraftGuardTheory.set_policy_def])
QED

Theorem mouse_no_key[local]:
  ¬MEM (Key k) (mouse p fin)
Proof
  rw[mouse_def] >> rpt CASE_TAC >> rw[]
QED

Theorem tty_feed_no_grant:
  b ≠ 7 ⇒ ¬MEM (Key 7) (SND (tty_feed p b))
Proof
  rw[tty_feed_def, mouse_no_key]
QED

Theorem lhandle_keeps_revoked:
  ¬granted cp.wsb p ∧ ev ≠ Key 7 ⇒ ¬granted (FST (lhandle cc cp ev)).wsb p
Proof
  Cases_on `ev` >> rw[lhandle_def] >> rpt CASE_TAC >> gvs[reframe_def] >>
  irule ws_step_keeps_revoked >> simp[]
QED

Theorem lsteps_keeps_revoked:
  ∀evs cp. ¬granted cp.wsb p ∧ ¬MEM (Key 7) evs ⇒
           ¬granted (FST (lsteps cc cp evs)).wsb p
Proof
  Induct >> rw[lsteps_def, pairTheory.UNCURRY] >>
  first_x_assum irule >> simp[] >> irule lhandle_keeps_revoked >> simp[]
QED

Theorem lfeed_keeps_revoked:
  ∀bs cp. ¬granted cp.wsb p ∧ ¬MEM 7 bs ⇒ ¬granted (FST (lfeed cc cp bs)).wsb p
Proof
  Induct >> rw[lfeed_def, pairTheory.UNCURRY] >>
  first_x_assum irule >> simp[] >>
  irule lsteps_keeps_revoked >> simp[tty_feed_no_grant]
QED

Theorem foldl_boot_keeps_revoked[local]:
  ∀calls cp. ¬granted cp.wsb p ∧ EVERY (λxs. HD xs = 1 ∨ HD xs = 2) calls ⇒
             ¬granted (FOLDL wcall cp calls).wsb p
Proof
  Induct >> rw[] >> first_x_assum irule >> simp[] >>
  irule ws_step_keeps_revoked >> simp[]
QED

Theorem lturn_keeps_revoked:
  ¬granted st.lcp.wsb p ∧ no_grant r ⇒ ¬granted (FST (lturn st r)).lcp.wsb p
Proof
  rw[lturn_def, lconfig_def, pairTheory.UNCURRY]
  >- (simp[cconfig_def] >> irule foldl_boot_keeps_revoked >>
      simp[boot_calls_def, wired_def, statics_def])
  >- (gvs[cturn_def, cupdate_def, crewire_def] >> rw[] >> rpt CASE_TAC >> gvs[] >>
      TRY (irule ws_step_keeps_revoked >> simp[] >> NO_TAC) >>
      irule lfeed_keeps_revoked >> gvs[no_grant_def])
QED

(* After the compositor's board has revoked resident p (ctrl-R on its
   surface, the worker's request [5;p;0]), and as long as no ctrl-G is typed,
   p stays revoked: every update it sends is refused (living_revoked_refused)
   and no event is routed to it (lroute).  This is the worker's
   wire_revoked_provider_stays_silent for the running display, with the
   "no grant in between" stated on the records the display consumes. *)
Theorem living_revoked_stays:
  ∀J st. ¬granted st.lcp.wsb p ∧ EVERY no_grant J ⇒ ¬granted (lturns st J).lcp.wsb p
Proof
  Induct >> rw[lturns_def] >> first_x_assum irule >> simp[] >>
  irule lturn_keeps_revoked >> simp[]
QED

Theorem lroute_granted:
  MEM m (lroute cc cp kind i x y arg) ⇒ ∃r rest. m = r :: rest ∧ granted cp.wsb r ∧ r ≠ 1
Proof
  strip_tac >> qpat_x_assum `MEM _ _` mp_tac >> simp[lroute_def] >>
  rpt CASE_TAC >> rw[lmsg_def] >> gvs[]
QED
