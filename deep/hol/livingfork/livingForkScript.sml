(*
  The fork of the living display.

  living_gate_world: the gate resident (role 8, vat 9 in deep/living) is the
  only resident that addresses the outside world (255).  On any records a
  strict gate consumes, the world-addressed messages it emits (colour byte
  removed) are exactly the effects it held when each ENACT arrived, once
  each, in the order they arrived; DISCARD drops what is held.  With the
  names removed this is a buffer flushed on a signal: routine.  Its use is
  living_gate_silent: a branch that is never sent ENACT says nothing to the
  world, decided by the code that runs in the branch.

  living_fork_refines: the fork machine of vatFork over the vats of the
  running program (every vat runs living_prog): whatever is forked, guessed,
  dropped and enacted, the world log is the observation of one run of the
  living display on the inputs that really arrived.  The cuts a fork or an
  enactment needs are the ones deep/living takes while it runs
  (livingShot.living_capture gives sub, local and consistent).
*)
Theory livingFork
Ancestors
  living livingProg livingShot vatSys vatCut vatFork
Libs
  preamble

(* a record as the resident turn reads it: sender, kind, arguments *)
Definition gmsg_def:
  gmsg (r:num list) = (lnth 1 r, lnth 5 r, DROP 6 r)
End

Definition is_effect_def:
  is_effect ((snd:num), (kind:num), (args:num list)) ⇔ kind = 10 ∧ snd ≠ 255 ∧ snd ≠ 1
End
Definition is_enact_def:
  is_enact ((snd:num), (kind:num), (args:num list)) ⇔ snd = 255 ∧ kind = 11
End
Definition is_discard_def:
  is_discard ((snd:num), (kind:num), (args:num list)) ⇔ snd = 255 ∧ kind = 13
End

(* what the outside world receives from a strict gate holding h, on ms *)
Definition released_def:
  released h [] = [] ∧
  released h (m::ms) =
    if is_effect m then released (h ++ [(FST m, TAKE 8 (SND (SND m)))]) ms
    else if is_enact m then
      MAP (λ(u:num,p). 255n :: 12n :: u :: p) h ++ released [] ms
    else if is_discard m then released [] ms
    else released h ms
End

(* everything a vat emits on a list of records *)
Definition lrun_def:
  lrun st [] = [] ∧
  lrun st (r::rs) = SND (lturn st r) ++ lrun (FST (lturn st r)) rs
End

Definition to_world_def:
  to_world (os : num list list) = FILTER (λm. m ≠ [] ∧ HD m = 255) os
End

Definition uncol_def:
  uncol (m : num list) = case m of d::c::rest => d :: rest | _ => m
End

Theorem to_world_rupd[simp]:
  to_world (SND (rupd cc r b)) = []
Proof
  simp[rupd_def, to_world_def, lmsg_def]
QED

Theorem to_world_append[simp]:
  to_world (a ++ b) = to_world a ++ to_world b
Proof
  simp[to_world_def, FILTER_APPEND]
QED

Theorem rupd_rb[simp]:
  (FST (rupd cc r b)).rb = b
Proof
  simp[rupd_def]
QED

Theorem world_effects[simp]:
  ∀h. MAP uncol (to_world (MAP (λ(u,p). lmsg cc 255 12 (u::p)) h)) =
      MAP (λ(u:num,p). 255n :: 12n :: u :: p) h
Proof
  simp[to_world_def, lmsg_def] >> gen_tac >>
  `FILTER (λm. m ≠ [] ∧ HD m = 255) (MAP (λ(u,p). 255::cbyte cc::12::u::p) h) =
   MAP (λ(u,p). 255::cbyte cc::12::u::p) h` by
    simp[FILTER_EQ_ID, EVERY_MAP, EVERY_MEM, FORALL_PROD] >>
  simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >>
  simp[FORALL_PROD, uncol_def]
QED

(* the resident turn of a strict gate, one message *)
Theorem gate_rturn:
  ∀r h rl cc snd kind args ms.
  r.rb = RGate 0 h rl ⇒
  ∃h' rl'. (FST (rturn cc r snd kind args)).rb = RGate 0 h' rl' ∧
    MAP uncol (to_world (SND (rturn cc r snd kind args))) ++ released h' ms =
    released h ((snd, kind, args) :: ms)
Proof
  strip_tac >>
  simp[rturn_def, released_def, is_effect_def, is_enact_def, is_discard_def] >>
  rpt (pairarg_tac >> gvs[]) >> rw[] >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  gvs[rupd_def, to_world_def, lmsg_def] >>
  TRY (qpat_x_assum `_ = rupd _ _ _` (assume_tac o GSYM)) >>
  gvs[rupd_def, to_world_def, lmsg_def, FILTER_APPEND] >>
  TRY (qexistsl_tac [`h`,`rl`] >> simp[] >> NO_TAC) >>
  metis_tac[world_effects, to_world_def]
QED

Theorem living_gate_world:
  ∀rs st hl rl.
    st.lrole = 8 ∧ st.lrs.rb = RGate 0 hl rl ⇒
    MAP uncol (to_world (lrun st rs)) = released hl (MAP gmsg rs)
Proof
  Induct >- simp[lrun_def, released_def, to_world_def] >>
  qx_gen_tac `r` >> rpt strip_tac >> simp[lrun_def] >>
  Cases_on `lnth 1 r = 255 ∧ lnth 5 r = 0`
  >- (
    `FST (lturn st r) = st with lcc := MAX st.lcc (lnth 4 r) ∧ SND (lturn st r) = []` by
      gvs[lturn_def, lconfig_def] >>
    simp[gmsg_def, released_def, is_effect_def, is_enact_def, is_discard_def,
         to_world_def] >>
    fs[to_world_def] >> first_x_assum irule >> simp[]) >>
  qabbrev_tac `cc = MAX st.lcc (lnth 4 r)` >>
  `FST (lturn st r) = st with <| lcc := cc;
                                 lrs := FST (rturn cc st.lrs (lnth 1 r) (lnth 5 r) (DROP 6 r)) |> ∧
   SND (lturn st r) = SND (rturn cc st.lrs (lnth 1 r) (lnth 5 r) (DROP 6 r))` by
    (simp[lturn_def, UNCURRY, Abbr `cc`] >> gvs[]) >>
  qspecl_then [`st.lrs`,`hl`,`rl`,`cc`,`lnth 1 r`,`lnth 5 r`,`DROP 6 r`,`MAP gmsg rs`]
    mp_tac gate_rturn >>
  simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`FST (lturn st r)`,`h'`,`rl'`] mp_tac) >>
  simp[] >> strip_tac >>
  simp[gmsg_def] >> metis_tac[APPEND_ASSOC]
QED

Theorem released_silent:
  ∀ms h. EVERY (λm. ¬is_enact m) ms ⇒ released h ms = []
Proof
  Induct >> rw[released_def]
QED

(* A strict gate that is never sent ENACT says nothing to the world. *)
Theorem living_gate_silent:
  st.lrole = 8 ∧ st.lrs.rb = RGate 0 h rl ∧
  EVERY (λr. ¬(lnth 1 r = 255 ∧ lnth 5 r = 11)) rs ⇒
  to_world (lrun st rs) = []
Proof
  strip_tac >> drule_all living_gate_world >> disch_then (qspec_then `rs` mp_tac) >>
  `released h (MAP gmsg rs) = []` by
    (irule released_silent >> fs[EVERY_MAP, EVERY_MEM, gmsg_def, is_enact_def]) >>
  simp[] >> strip_tac >> Cases_on `to_world (lrun st rs)` >> gvs[]
QED

(* The fork machine over the living display that runs. *)
Theorem living_fork_refines:
  RTC (fstep (λd. d = 255w) living_roots) (finit living_roots) f ⇒
  reach living_roots f.trunk ∧ orun (λd. d = 255w) (minit living_roots) f.world f.trunk ∧
  ins f.world = f.trunk.out usr
Proof
  strip_tac >> drule fork_refines >> drule fork_exact >> simp[]
QED
