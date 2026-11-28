(*
  Four small systems of vats that refute natural claims about captures.

    event_without_trace     a live restore can consume a new event and show
                            nothing: the surface is unchanged, the history is
                            not.  The frozen restore never consumes it.
    live_moves_unprompted   a live restore can change its surface with no new
                            event: a message that was pending at the capture
                            is consumed and answered.  The frozen restore
                            never changes.
    order_matters           two reachable states with the same spools and the
                            same SET of consumed messages answer the same
                            probe differently: the journal is a list.
                            (logs_decide: with the same lists they are equal.)
    cyclic_cut_unreachable  logs in which every vat's log replays on its own
                            and every consumed message is in a spool, and
                            which no run of the system produces.

  Every vat here is `vat_of step st` for a pure turn function (vatMachine).
*)
Theory vatWitness
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut vatMachine vatLive
Libs
  preamble

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---------- steps of a vat built from a turn function ---------- *)

(* a vat in the middle of a turn: state st, outputs os still to emit *)
Definition vpos_def:
  vpos step (st:'st) os = (itree_unfold (mnext step) (after (st,os)) : 'r vtree)
End

Theorem vpos_nil:
  (vpos step (st:'st) [] : 'r vtree) = vat_of step st
Proof
  simp[vpos_def, vatMachineTheory.vat_of_def, after_def]
QED

Theorem vat_idle:
  (vat_of step (st:'st) : 'r vtree) =
    Vis (ExtCall «jget», [], REPLICATE 64 0w)
      (λa. itree_unfold (mnext step)
             (case a of
              | INR r => if HD r = 1w then after (step st r) else Rcv st r
              | INL e => Idle st))
Proof
  simp[vatMachineTheory.vat_of_def] >>
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem vpos_cons:
  (vpos step (st:'st) (x::t) : 'r vtree) =
    Vis (ExtCall «emit», x, []) (λa. vpos step st t)
Proof
  simp[vpos_def] >>
  `after (st,x::t) = Out st (x::t)` by simp[after_def] >>
  pop_assum SUBST1_TAC >>
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem vat_idle_k:
  (vat_of step (st:'st) : 'r vtree) = Vis (ExtCall «jget», [], b) k ⇒
  k (INR (rec_of u i m)) =
    vpos step (FST (step st (rec_of u i m))) (SND (step st (rec_of u i m)))
Proof
  rw[vat_idle] >> simp[rec_of_def, vpos_def]
QED

Theorem usr_lits[simp]:
  1w ≠ usr ∧ 2w ≠ usr ∧ usr ≠ 1w ∧ usr ≠ 2w
Proof
  EVAL_TAC
QED

Theorem do_inj:
  ∀(s:'r sys) m.
    ∃s2. mstep (Inj m) s s2 ∧ s2.pos = s.pos ∧ s2.hist = s.hist ∧
         s2.out = (usr =+ s.out usr ++ [m]) s.out
Proof
  rpt gen_tac >>
  qexists_tac `s with out := (usr =+ s.out usr ++ [m]) s.out` >>
  simp[mstep_cases]
QED

(* an idle vat consumes a pending message addressed to it and starts the
   turn on its record *)
Theorem do_dlv:
  ∀(s:'r sys) v u i step (st:'st) st2 os.
    v ≠ usr ∧ s.pos v = vat_of step st ∧ i < LENGTH (s.out u) ∧
    dest (EL i (s.out u)) = v ∧ (∀w. ¬MEM (u,i) (s.hist w)) ∧
    step st (rec_of u i (EL i (s.out u))) = (st2,os) ⇒
    ∃s2. mstep (Dlv v u i) s s2 ∧
         s2.pos = (v =+ vpos step st2 os) s.pos ∧ s2.out = s.out ∧
         s2.hist = (v =+ s.hist v ++ [(u,i)]) s.hist
Proof
  rpt strip_tac >>
  qexists_tac `s with <| pos := (v =+ vpos step st2 os) s.pos;
                         hist := (v =+ s.hist v ++ [(u,i)]) s.hist |>` >>
  simp[mstep_cases] >>
  qexistsl_tac [`REPLICATE 64 0w`,
    `λa. itree_unfold (mnext step)
           (case a of
            | INR r => if HD r = 1w then after (step st r) else Rcv st r
            | INL e => Idle st)`] >>
  simp[GSYM vat_idle] >> simp[rec_of_def, vpos_def]
QED

(* a vat with outputs left performs the next one *)
Theorem do_emt:
  ∀(s:'r sys) v step (st:'st) x t.
    v ≠ usr ∧ s.pos v = vpos step st (x::t) ⇒
    ∃s2. mstep (Emt v) s s2 ∧
         s2.pos = (v =+ vpos step st t) s.pos ∧ s2.hist = s.hist ∧
         s2.out = (v =+ s.out v ++ [x]) s.out
Proof
  rpt strip_tac >>
  qexists_tac `s with <| pos := (v =+ vpos step st t) s.pos;
                         out := (v =+ s.out v ++ [x]) s.out |>` >>
  simp[mstep_cases, vpos_cons]
QED

Theorem reach_init:
  reach roots (minit roots : 'r sys)
Proof
  simp[reach_def, msteps_def]
QED

Theorem reach_step:
  reach roots a ∧ mstep l a (b:'r sys) ⇒ reach roots b
Proof
  rw[reach_def, msteps_def] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> metis_tac[]
QED

(* the payload of the record of a message: its bytes after the address *)
Theorem rec_el4:
  EL 4 (rec_of u i (d::p::q)) = p
Proof
  simp[rec_of_def]
QED

Theorem rec_el5:
  EL 5 (rec_of u i (d::p::x::q)) = x
Proof
  simp[rec_of_def]
QED

Theorem frozen_logs_stay:
  msteps (frozen (s:'r sys)) (f:'r sys) ⇒
  f.hist = s.hist ∧ ∀v. v ≠ usr ⇒ f.out v = s.out v
Proof
  strip_tac >>
  mp_tac (Q.ISPECL [`f:'r sys`,`s:'r sys`]
            (SRULE [PULL_FORALL] frozen_stays)) >>
  simp[same_logs_def]
QED

(* the vat that consumes and says nothing *)
Definition silent_def:
  silent (s:unit) (r:word8 list) = (s, []:word8 list list)
End

(* ---------- 4. an event consumed without a trace on the surface ---------- *)

Definition quiet_roots_def:
  quiet_roots (v:word8) = (vat_of silent () : unit vtree)
End

Theorem event_without_trace_sys:
  ∃s1 s2.
    mstep (Inj [1w]) (minit quiet_roots) s1 ∧ mstep (Dlv 1w usr 0) s1 s2 ∧
    reach quiet_roots s2 ∧
    (∀v. v ≠ usr ⇒ s2.out v = (minit quiet_roots).out v) ∧
    s2.hist 1w = [(usr,0)] ∧ ¬pending s2 usr 0 ∧
    ∀f:unit sys. msteps (frozen (minit quiet_roots)) f ⇒
        f.hist 1w = [] ∧ (f.out usr ≠ [] ⇒ pending f usr 0)
Proof
  qspecl_then [`minit quiet_roots`,`[1w]`] strip_assume_tac do_inj >>
  rename1 `mstep (Inj _) _ s1` >>
  qspecl_then [`s1`,`1w`,`usr`,`0`,`silent`,`()`,`()`,`[]`] mp_tac do_dlv >>
  impl_tac
  >- simp[minit_def, upd, quiet_roots_def, dest_def, silent_def] >>
  strip_tac >> rename1 `mstep (Dlv _ _ _) s1 s2` >>
  qexistsl_tac [`s1`,`s2`] >>
  `reach quiet_roots s2` by metis_tac[reach_step, reach_init] >>
  `¬pending s2 usr 0` by
    (simp[pending_def, upd, minit_def] >> TRY disj2_tac >>
     qexists_tac `1w` >> simp[upd, minit_def]) >>
  `∀f:unit sys. msteps (frozen (minit quiet_roots)) f ⇒
       f.hist 1w = [] ∧ (f.out usr ≠ [] ⇒ pending f usr 0)` by
    (gen_tac >> strip_tac >> drule frozen_logs_stay >>
     simp[minit_def, pending_def] >> Cases_on `f.out usr` >> simp[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[upd, minit_def]
QED

Theorem event_without_trace:
  ∃(roots:word8 -> unit vtree) s1 s2.
    mstep (Inj [1w]) (minit roots) s1 ∧ mstep (Dlv 1w usr 0) s1 s2 ∧
    reach roots s2 ∧
    (∀v. v ≠ usr ⇒ s2.out v = (minit roots).out v) ∧
    s2.hist 1w = [(usr,0)] ∧ ¬pending s2 usr 0 ∧
    ∀f:unit sys. msteps (frozen (minit roots)) f ⇒
        f.hist 1w = [] ∧ (f.out usr ≠ [] ⇒ pending f usr 0)
Proof
  qexists_tac `quiet_roots` >> ACCEPT_TAC event_without_trace_sys
QED

(* ---------- 3. a live restore moves with no new event ---------- *)

(* the echo: every record is answered with a message to the screen (254)
   carrying the record's first payload byte *)
Definition echo_step_def:
  echo_step (s:unit) (r:word8 list) = (s, [[254w:word8; EL 4 r]])
End

Definition echo_roots_def:
  echo_roots (v:word8) =
    if v = 1w then (vat_of echo_step () : unit vtree) else vat_of silent ()
End

Theorem live_moves_unprompted_sys:
  ∃s s1 s2.
    mstep (Inj [1w;5w]) (minit echo_roots) s ∧ reach echo_roots s ∧
    pending s usr 0 ∧
    mstep (Dlv 1w usr 0) s s1 ∧ mstep (Emt 1w) s1 s2 ∧
    s.out 1w = [] ∧ s2.out 1w = [[254w;5w]] ∧
    ∀f:unit sys. msteps (frozen s) f ⇒ f.out 1w = []
Proof
  qspecl_then [`minit echo_roots`,`[1w;5w]`] strip_assume_tac do_inj >>
  rename1 `mstep (Inj _) _ s` >>
  qspecl_then [`s`,`1w`,`usr`,`0`,`echo_step`,`()`,`()`,`[[254w;5w]]`]
    mp_tac do_dlv >>
  impl_tac
  >- simp[minit_def, upd, echo_roots_def, dest_def, echo_step_def, rec_el4] >>
  strip_tac >> rename1 `mstep (Dlv _ _ _) s s1` >>
  qspecl_then [`s1`,`1w`,`echo_step`,`()`,`[254w;5w]`,`[]`] mp_tac do_emt >>
  impl_tac >- simp[upd] >>
  strip_tac >> rename1 `mstep (Emt _) s1 s2` >>
  qexistsl_tac [`s`,`s1`,`s2`] >>
  `reach echo_roots s` by metis_tac[reach_step, reach_init] >>
  `s.out 1w = []` by simp[upd, minit_def] >>
  simp[upd, pending_def, minit_def] >>
  rpt strip_tac >> drule frozen_logs_stay >> simp[upd, minit_def]
QED

Theorem live_moves_unprompted:
  ∃(roots:word8 -> unit vtree) s s1 s2.
    mstep (Inj [1w;5w]) (minit roots) s ∧ reach roots s ∧
    pending s usr 0 ∧
    mstep (Dlv 1w usr 0) s s1 ∧ mstep (Emt 1w) s1 s2 ∧
    s.out 1w = [] ∧ s2.out 1w = [[254w;5w]] ∧
    ∀f:unit sys. msteps (frozen s) f ⇒ f.out 1w = []
Proof
  qexists_tac `echo_roots` >> ACCEPT_TAC live_moves_unprompted_sys
QED

(* ---------- 2. the order of consumption matters ---------- *)

(* a last-writer register: a record whose first payload byte is 1 sets the
   state to the second payload byte and says nothing; any other record is
   answered with a message to the screen (254) showing the state *)
Definition reg_step_def:
  reg_step (st:word8) (r:word8 list) =
    if EL 4 r = 1w then (EL 5 r, []:word8 list list)
    else (st, [[254w; st]])
End

Definition reg_roots_def:
  reg_roots (v:word8) =
    if v = 1w then (vat_of reg_step 0w : unit vtree) else vat_of silent ()
End

Theorem reg_set[local]:
  ∀(s:unit sys) i x st.
    s.pos 1w = vat_of reg_step st ∧ i < LENGTH (s.out usr) ∧
    EL i (s.out usr) = [1w;1w;x] ∧ (∀w. ¬MEM (usr,i) (s.hist w)) ⇒
    ∃s2. mstep (Dlv 1w usr i) s s2 ∧ s2.pos 1w = vat_of reg_step x ∧
         s2.out = s.out ∧ s2.hist = (1w =+ s.hist 1w ++ [(usr,i)]) s.hist
Proof
  rpt strip_tac >>
  qspecl_then [`s`,`1w`,`usr`,`i`,`reg_step`,`st`,`x`,`[]`] mp_tac do_dlv >>
  impl_tac >- simp[dest_def, reg_step_def, rec_el4, rec_el5] >>
  strip_tac >> qexists_tac `s2` >> simp[upd, vpos_nil]
QED

Theorem reg_probe[local]:
  ∀(s:unit sys) i st.
    s.pos 1w = vat_of reg_step st ∧ i < LENGTH (s.out usr) ∧
    EL i (s.out usr) = [1w;2w] ∧ (∀w. ¬MEM (usr,i) (s.hist w)) ⇒
    ∃s2 s3. mstep (Dlv 1w usr i) s s2 ∧ mstep (Emt 1w) s2 s3 ∧
            s3.out 1w = s.out 1w ++ [[254w;st]]
Proof
  rpt strip_tac >>
  qspecl_then [`s`,`1w`,`usr`,`i`,`reg_step`,`st`,`st`,`[[254w;st]]`]
    mp_tac do_dlv >>
  impl_tac >- simp[dest_def, reg_step_def, rec_el4] >>
  strip_tac >>
  qspecl_then [`s2`,`1w`,`reg_step`,`st`,`[254w;st]`,`[]`] mp_tac do_emt >>
  impl_tac >- simp[upd] >>
  disch_then (qx_choose_then `s3` strip_assume_tac) >>
  qexistsl_tac [`s2`,`s3`] >> simp[upd]
QED

Theorem reg_pair[local]:
  ∀(s:unit sys) i j x y st.
    reach reg_roots s ∧ s.pos 1w = vat_of reg_step st ∧ (∀w. s.hist w = []) ∧
    i < LENGTH (s.out usr) ∧ j < LENGTH (s.out usr) ∧ i ≠ j ∧
    EL i (s.out usr) = [1w;1w;x] ∧ EL j (s.out usr) = [1w;1w;y] ⇒
    ∃a. reach reg_roots a ∧ a.pos 1w = vat_of reg_step y ∧ a.out = s.out ∧
        a.hist 1w = [(usr,i);(usr,j)] ∧ ∀w. w ≠ 1w ⇒ a.hist w = []
Proof
  rpt strip_tac >>
  qspecl_then [`s`,`i`,`x`,`st`] mp_tac reg_set >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`s2`,`j`,`y`,`x`] mp_tac reg_set >>
  impl_tac >- (simp[upd] >> rw[]) >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  `reach reg_roots a` by metis_tac[reach_step] >>
  qexists_tac `a` >> simp[upd]
QED

Theorem reg_base[local]:
  ∃s:unit sys.
    reach reg_roots s ∧ s.pos 1w = vat_of reg_step 0w ∧
    s.out usr = [[1w;1w;7w];[1w;1w;9w]] ∧ (∀v. v ≠ usr ⇒ s.out v = []) ∧
    ∀w. s.hist w = []
Proof
  qspecl_then [`minit reg_roots`,`[1w;1w;7w]`]
    (qx_choose_then `s1` strip_assume_tac) do_inj >>
  qspecl_then [`s1`,`[1w;1w;9w]`]
    (qx_choose_then `s2` strip_assume_tac) do_inj >>
  `reach reg_roots s2` by metis_tac[reach_step, reach_init] >>
  qexists_tac `s2` >> simp[upd, minit_def, reg_roots_def]
QED

Theorem reg_show[local]:
  ∀(a:unit sys) st.
    a.pos 1w = vat_of reg_step st ∧ LENGTH (a.out usr) = 2 ∧ a.out 1w = [] ∧
    (∀w. ¬MEM (usr,2) (a.hist w)) ⇒
    ∃a1 a2 a3. mstep (Inj [1w;2w]) a a1 ∧ mstep (Dlv 1w usr 2) a1 a2 ∧
               mstep (Emt 1w) a2 a3 ∧ a3.out 1w = [[254w;st]]
Proof
  rpt strip_tac >>
  qspecl_then [`a`,`[1w;2w]`] (qx_choose_then `a1` strip_assume_tac) do_inj >>
  qspecl_then [`a1`,`2`,`st`] mp_tac reg_probe >>
  impl_tac >- simp[upd, EL_APPEND_EQN] >>
  strip_tac >> qexistsl_tac [`a1`,`s2`,`s3`] >> gvs[upd]
QED

Theorem order_matters_sys:
  ∃a b a1 a2 a3 b1 b2 b3.
    reach reg_roots a ∧ reach reg_roots b ∧ a.out = b.out ∧
    (∀v. set (a.hist v) = set (b.hist v)) ∧
    a.hist 1w = [(usr,0);(usr,1)] ∧ b.hist 1w = [(usr,1);(usr,0)] ∧
    mstep (Inj [1w;2w]) a a1 ∧ mstep (Dlv 1w usr 2) a1 a2 ∧
    mstep (Emt 1w) a2 a3 ∧
    mstep (Inj [1w;2w]) b b1 ∧ mstep (Dlv 1w usr 2) b1 b2 ∧
    mstep (Emt 1w) b2 b3 ∧
    a3.out 1w = [[254w;9w]] ∧ b3.out 1w = [[254w;7w]]
Proof
  strip_assume_tac reg_base >>
  qspecl_then [`s`,`0`,`1`,`7w`,`9w`,`0w`] mp_tac reg_pair >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  qspecl_then [`s`,`1`,`0`,`9w`,`7w`,`0w`] mp_tac reg_pair >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  qspecl_then [`a`,`9w`] mp_tac reg_show >>
  impl_tac >- (simp[] >> gen_tac >> Cases_on `w = 1w` >> simp[]) >>
  disch_then (qx_choosel_then [`a1`,`a2`,`a3`] strip_assume_tac) >>
  qspecl_then [`b`,`7w`] mp_tac reg_show >>
  impl_tac >- (simp[] >> gen_tac >> Cases_on `w = 1w` >> simp[]) >>
  disch_then (qx_choosel_then [`b1`,`b2`,`b3`] strip_assume_tac) >>
  qexistsl_tac [`a`,`b`,`a1`,`a2`,`a3`,`b1`,`b2`,`b3`] >> simp[] >>
  gen_tac >> Cases_on `v = 1w` >> simp[EXTENSION] >> metis_tac[]
QED

Theorem order_matters:
  ∃(roots:word8 -> unit vtree) a b a1 a2 a3 b1 b2 b3.
    reach roots a ∧ reach roots b ∧ a.out = b.out ∧
    (∀v. set (a.hist v) = set (b.hist v)) ∧
    a.hist 1w = [(usr,0);(usr,1)] ∧ b.hist 1w = [(usr,1);(usr,0)] ∧
    mstep (Inj [1w;2w]) a a1 ∧ mstep (Dlv 1w usr 2) a1 a2 ∧
    mstep (Emt 1w) a2 a3 ∧
    mstep (Inj [1w;2w]) b b1 ∧ mstep (Dlv 1w usr 2) b1 b2 ∧
    mstep (Emt 1w) b2 b3 ∧
    a3.out 1w = [[254w;9w]] ∧ b3.out 1w = [[254w;7w]]
Proof
  qexists_tac `reg_roots` >> ACCEPT_TAC order_matters_sys
QED

(* the positive counterpart: with the journals as lists (and the spools),
   two reachable states are the same state *)
Theorem logs_decide:
  reach roots (a:'r sys) ∧ reach roots b ∧ a.hist = b.hist ∧ a.out = b.out ⇒
  a = b
Proof
  metis_tac[reach_minv, logs_determine]
QED

(* ---------- 1. logs that replay locally, lose no message, and are the
   logs of no run ---------- *)

(* answer every record with one message addressed to x *)
Definition say_def:
  say (x:word8) (s:unit) (r:word8 list) = (s, [[x]])
End

Definition cyc_roots_def:
  cyc_roots (v:word8) =
    if v = 1w then (vat_of (say 2w) () : unit vtree)
    else if v = 2w then vat_of (say 1w) ()
    else vat_of silent ()
End

(* vat 1 has consumed vat 2's first message and sent its own first message;
   vat 2 likewise with vat 1's *)
Definition cyc_J_def:
  cyc_J (v:word8) =
    if v = 1w then [(2w:word8,0:num)] else if v = 2w then [(1w,0)] else []
End

Definition cyc_G_def:
  cyc_G (v:word8) =
    if v = 1w then [[2w:word8]] else if v = 2w then [[1w]] else []
End

Theorem say_run[local]:
  mrun (vat_of (say x) () : unit vtree) [rec_of u i m] [[x]]
       (vat_of (say x) ())
Proof
  irule mrun_vat_of >> simp[mfold_def, say_def, rec_of_def]
QED

Theorem cyc_local:
  local cyc_roots cyc_J cyc_G
Proof
  simp[local_def] >> conj_tac >- simp[cyc_J_def] >>
  rpt strip_tac >>
  Cases_on `v = 1w`
  >- (qexists_tac `vat_of (say 2w) ()` >>
      simp[cyc_roots_def, cyc_J_def, cyc_G_def, recs_def, say_run]) >>
  Cases_on `v = 2w`
  >- (qexists_tac `vat_of (say 1w) ()` >>
      simp[cyc_roots_def, cyc_J_def, cyc_G_def, recs_def, say_run]) >>
  qexists_tac `cyc_roots v` >>
  simp[cyc_J_def, cyc_G_def, recs_def] >> simp[Once mrun_cases]
QED

Theorem cyc_consistent:
  consistent cyc_J cyc_G
Proof
  simp[consistent_def, cyc_J_def] >> rpt gen_tac >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >> gvs[cyc_G_def]
QED

(* In every reachable state: the other vats stand at their roots and have
   said nothing; and unless vat 1 or vat 2 has consumed a message from the
   outside, neither has consumed or said anything. *)
Definition cyc_inv_def:
  cyc_inv (s:unit sys) ⇔
    (∀v. v ≠ 1w ∧ v ≠ 2w ∧ v ≠ usr ⇒ s.pos v = cyc_roots v ∧ s.out v = []) ∧
    ((∀j. ¬MEM (usr,j) (s.hist 1w) ∧ ¬MEM (usr,j) (s.hist 2w)) ⇒
     s.out 1w = [] ∧ s.out 2w = [] ∧ s.hist 1w = [] ∧ s.hist 2w = [] ∧
     s.pos 1w = cyc_roots 1w ∧ s.pos 2w = cyc_roots 2w)
End

Theorem cyc_roots_not_emit[local]:
  cyc_roots v ≠ Vis (ExtCall «emit», x, []) k
Proof
  rw[cyc_roots_def, vat_idle]
QED

Theorem cyc_other_k[local]:
  v ≠ 1w ∧ v ≠ 2w ∧ cyc_roots v = Vis (ExtCall «jget», [], b) k ⇒
  k (INR (rec_of u i m)) = cyc_roots v
Proof
  strip_tac >>
  `cyc_roots v = vat_of silent ()` by
    (rewrite_tac[cyc_roots_def] >> simp[]) >>
  pop_assum SUBST_ALL_TAC >> drule vat_idle_k >>
  simp[silent_def, vpos_nil]
QED

Theorem cyc_inv_step[local]:
  cyc_inv s ∧ mstep l s s2 ⇒ cyc_inv s2
Proof
  strip_tac >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases])
  >- (gvs[cyc_inv_def, upd] >> rw[] >> gvs[])
  >- (
    `s.pos v ≠ cyc_roots v` by simp[cyc_roots_not_emit] >>
    `(v = 1w ∨ v = 2w) ∧
     ∃j. MEM (usr,j) (s.hist 1w) ∨ MEM (usr,j) (s.hist 2w)` by
      metis_tac[cyc_inv_def] >>
    gvs[cyc_inv_def, upd] >> metis_tac[])
  >- (
    qabbrev_tac `d = dest (EL i (s.out u))` >>
    `s2.out = s.out ∧ s2.hist = (d =+ s.hist d ++ [(u,i)]) s.hist ∧
     s2.pos = (d =+ k (INR (rec_of u i (EL i (s.out u))))) s.pos` by simp[] >>
    qpat_x_assum `s2 = _` kall_tac >>
    qpat_x_assum `cyc_inv s` (strip_assume_tac o SRULE [cyc_inv_def]) >>
    `∀w. w ≠ 1w ∧ w ≠ 2w ∧ w ≠ usr ⇒ s2.pos w = cyc_roots w` by
      (rpt strip_tac >> Cases_on `d = w` >> asm_simp_tac (srw_ss()) [upd] >>
       irule cyc_other_k >> metis_tac[]) >>
    simp[cyc_inv_def] >> strip_tac >>
    `∀j. ¬MEM (usr,j) (s.hist 1w) ∧ ¬MEM (usr,j) (s.hist 2w)` by
      (gen_tac >>
       qpat_assum `∀j. ¬MEM _ _ ∧ ¬MEM _ _` (qspec_then `j` mp_tac) >>
       simp_tac (srw_ss()) [upd] >> rw[] >> fs[]) >>
    qpat_x_assum `(∀j. _) ⇒ _` mp_tac >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    `u = usr` by (CCONTR_TAC >> `s.out u = []` by metis_tac[] >> fs[]) >>
    `d ≠ 1w ∧ d ≠ 2w` by
      (conj_tac >> strip_tac >>
       qpat_x_assum `∀j. ¬MEM _ ((_ =+ _) _ _) ∧ _` (qspec_then `i` mp_tac) >>
       simp[upd]) >>
    asm_simp_tac (srw_ss()) [upd])
QED

Theorem cyc_inv_steps[local]:
  ∀s s2. msteps s s2 ⇒ cyc_inv s ⇒ cyc_inv s2
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_INDUCT >> rw[] >>
  metis_tac[cyc_inv_step]
QED

Theorem cyc_reach_inv:
  reach cyc_roots s ⇒ cyc_inv s
Proof
  rw[reach_def] >> drule cyc_inv_steps >>
  simp[cyc_inv_def, minit_def]
QED

Theorem cyclic_cut_unreachable_sys:
  local cyc_roots cyc_J cyc_G ∧ consistent cyc_J cyc_G ∧
  (∃r. is_restore cyc_roots cyc_J cyc_G r) ∧
  ∀r. is_restore cyc_roots cyc_J cyc_G r ⇒ ¬reach cyc_roots r
Proof
  simp[cyc_local, cyc_consistent] >> conj_tac
  >- (irule is_restore_exists >> simp[cyc_local]) >>
  rpt strip_tac >> drule cyc_reach_inv >>
  gvs[is_restore_def, cyc_inv_def, cyc_J_def, cyc_G_def]
QED

Theorem cyclic_cut_unreachable:
  ∃(roots:word8 -> unit vtree) J G.
    local roots J G ∧ consistent J G ∧
    (∃r. is_restore roots J G r) ∧
    ∀r. is_restore roots J G r ⇒ ¬reach roots r
Proof
  qexistsl_tac [`cyc_roots`,`cyc_J`,`cyc_G`] >>
  ACCEPT_TAC cyclic_cut_unreachable_sys
QED
