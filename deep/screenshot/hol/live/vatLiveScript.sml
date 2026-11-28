(*
  Frozen and live restores of a captured system of vats.

  A capture is the logs of a state: its histories and spools (vatCut).
  There are two things to do with it.

    live     put every vat where its code stands after replaying its history
             (is_restore).  For a whole capture of a state that is the state
             itself (capture_restore); for a consistent cut it is a state the
             system could have been in (cut_reachable).
    frozen   keep the logs and give no vat a continuation: the surface as
             data.

  What the two have in common, and where they part:

    frozen_stays       nothing a frozen restore is given ever changes what
                       its vats have said or consumed.
    live_extends       every future of the live restore extends the frozen
                       logs (they are prefixes: nothing shown is unshown).
    still_same         as long as the logs of the vats have not grown, the
                       live system has taken no step of its own, and the
                       frozen restore can be given the same events and is
                       then the frozen form of the live state.
    first_step_shows   the first step a live vat takes (consuming an event,
                       or emitting) grows a log: it is observable, though
                       not necessarily on the surface (see vatWitness).

  So frozen and live agree exactly on the observations that read the logs
  at the capture, and for as long as no vat acts.  The claim that they
  differ "on the first event" is false in both directions; vatWitness has
  the two counterexamples.
*)
Theory vatLive
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut
Libs
  preamble

val upd = combinTheory.APPLY_UPDATE_THM;

Definition frozen_def:
  frozen (s:'r sys) = s with pos := K Div
End

(* the messages that are in a spool and in no history *)
Definition pending_def:
  pending (s:'r sys) u i ⇔ i < LENGTH (s.out u) ∧ ∀w. ¬MEM (u,i) (s.hist w)
End

(* the logs of the vats proper: everything but what the outside injected *)
Definition same_logs_def:
  same_logs (a:'r sys) (b:'r sys) ⇔
    a.hist = b.hist ∧ ∀v. v ≠ usr ⇒ a.out v = b.out v
End

Theorem frozen_logs:
  (frozen s).out = s.out ∧ (frozen s).hist = (s:'r sys).hist
Proof
  simp[frozen_def]
QED

(* a frozen restore only ever accepts injections *)
Theorem frozen_step:
  mstep l (frozen s) f ⇒
  ∃m. l = Inj m ∧
      f = frozen (s with out := (usr =+ s.out usr ++ [m]) (s:'r sys).out)
Proof
  rw[mstep_cases, frozen_def] >> gvs[]
QED

Theorem frozen_stays:
  ∀a f. msteps a f ⇒
    ∀s:'r sys. a = frozen s ⇒
      same_logs f s ∧ f.pos = K Div ∧ s.out usr ≼ f.out usr
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_INDUCT >> conj_tac
  >- simp[same_logs_def, frozen_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  drule frozen_step >> strip_tac >> gvs[] >>
  first_x_assum (qspec_then
    `s with out := (usr =+ s.out usr ++ [m]) s.out` mp_tac) >>
  simp[same_logs_def, upd] >> strip_tac >>
  metis_tac[IS_PREFIX_APPEND, APPEND_ASSOC]
QED

Theorem live_extends:
  msteps s (s2:'r sys) ⇒
  ∀v. (frozen s).out v ≼ s2.out v ∧ (frozen s).hist v ≼ s2.hist v
Proof
  rw[frozen_logs] >> metis_tac[msteps_mono]
QED

(* a step that leaves the vats' logs alone is an injection *)
Theorem quiet_step:
  mstep l s (s2:'r sys) ∧
  (∀v. v ≠ usr ⇒ s2.out v = s.out v ∧ s2.hist v = s.hist v) ⇒
  ∃m. l = Inj m
Proof
  strip_tac >> drule mstep_grows >>
  Cases_on `l` >> simp[vat_of_def] >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[] >> strip_tac >> res_tac >> gvs[]
QED

Theorem still_same:
  ∀s s2. msteps s (s2:'r sys) ⇒
    (∀v. v ≠ usr ⇒ s2.out v = s.out v ∧ s2.hist v = s.hist v) ⇒
    s2.pos = s.pos ∧ msteps (frozen s) (frozen s2)
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_STRONG_INDUCT >> conj_tac
  >- simp[] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `mstep l s s1` >>
  `msteps s1 s2` by simp[msteps_def] >>
  `∀v. v ≠ usr ⇒ s1.out v = s.out v ∧ s1.hist v = s.hist v` by
    (rpt strip_tac >>
     drule mstep_mono >> disch_then (qspec_then `v` strip_assume_tac) >>
     drule msteps_mono >> disch_then (qspec_then `v` strip_assume_tac) >>
     metis_tac[IS_PREFIX_ANTISYM]) >>
  `∃m. l = Inj m` by metis_tac[quiet_step] >>
  `∀v. v ≠ usr ⇒ s2.out v = s1.out v ∧ s2.hist v = s1.hist v` by metis_tac[] >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `frozen (s with out := (usr =+ s.out usr ++ [m]) s.out)` >>
  simp[] >> qexists_tac `Inj m` >>
  simp[mstep_cases, frozen_def]
QED

(* the first step of a vat's own is visible in the logs *)
Theorem first_step_shows:
  mstep l s (s2:'r sys) ∧ (∀m. l ≠ Inj m) ⇒
  ∃v. v ≠ usr ∧
      (LENGTH (s.out v) < LENGTH (s2.out v) ∨
       LENGTH (s.hist v) < LENGTH (s2.hist v))
Proof
  strip_tac >> qexists_tac `vat_of l` >>
  Cases_on `l` >> gvs[vat_of_def] >>
  qpat_x_assum `mstep _ _ _` (strip_assume_tac o SRULE [mstep_cases]) >>
  gvs[upd]
QED

(* ---------- what is enough, and upgrades ---------- *)

(* The logs are enough: two states that are replays of the same logs under
   the same code are the same state. *)
Theorem logs_determine:
  minv roots (a:'r sys) ∧ minv roots b ∧ a.hist = b.hist ∧ a.out = b.out ⇒
  a = b
Proof
  strip_tac >> irule is_restore_unique >>
  qexistsl_tac [`a.out`,`a.hist`,`roots`] >>
  conj_tac >- (irule capture_restore >> simp[]) >>
  gvs[] >> metis_tac[capture_restore]
QED

(* An upgrade at a state a: new code `roots2` and new continuations, such
   that the new code replays a's logs to the new continuations.  The logs
   are untouched, so every pending message is still pending, and every later
   state is a replay of its logs under the new code: later captures restore
   under the new code (cut_reachable_from). *)
Definition upgrade_def:
  upgrade roots2 (a:'r sys) (a2:'r sys) ⇔
    a2.hist = a.hist ∧ a2.out = a.out ∧ minv roots2 a2
End

Theorem upgrade_keeps_pending:
  upgrade roots2 a (a2:'r sys) ⇒ pending a2 = pending a
Proof
  rw[upgrade_def, pending_def, FUN_EQ_THM]
QED

Theorem upgrade_then_cut:
  upgrade roots2 a (a2:'r sys) ∧ msteps a2 s ∧
  (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧
  sub J G s ∧ local roots2 J G ∧ consistent J G ∧ is_restore roots2 J G r ⇒
  msteps a2 r ∧ msteps r s
Proof
  strip_tac >> gvs[upgrade_def] >>
  `∀v. a2.hist v ≼ J v ∧ a2.out v ≼ G v` by simp[] >>
  metis_tac[cut_reachable_from]
QED
