(*
  T1, Eval-free: resume by replay over CakeML's interaction-tree semantics.

  A program compiled for two machines A and B.  A has run, was given the FFI
  replies rs, and is paused at an FFI call.  B is started from its initial
  state and given the same replies.  Then B either runs out of memory during
  the replay, or pauses in a machine state whose remaining behaviour is a
  pruning of the same source residual that A's remaining behaviour prunes.

  Everything here is stated over upstream objects: itree_semantics,
  machine_sem_itree, prune, compile, installed.
*)
Theory resumeReplay
Ancestors
  itree itreeResidual itree_semantics itree_semanticsProps itree_semanticsEquiv
  target_itreeSem target_itreeProps backendProof backend_itreeProof
Libs
  preamble

(* ---------- prune is closed under residuals ---------- *)

Theorem prune_fits_target:
  ∀as s t.
    prune P exact s t ∧ EVERY P as ∧ fits t as ⇒
    fits s as ∧ asked s as = asked t as ∧
    ∃s' t'. follow s as = SOME s' ∧ follow t as = SOME t' ∧
            prune P exact s' t'
Proof
  Induct
  >- rw[fits_def, follow_def, asked_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `t` >> gvs[fits_def] >>
  qpat_x_assum `prune _ _ _ _` mp_tac >>
  simp[Once prune_cases] >> strip_tac >> gvs[] >>
  Cases_on `h` >> gvs[fits_def, follow_def, asked_def] >>
  rename1 `P (INR y)` >>
  first_x_assum (qspec_then `INR y` mp_tac) >> simp[] >> strip_tac >>
  last_x_assum drule >> simp[]
QED

Theorem prune_fits_source:
  ∀as s t.
    prune P exact s t ∧ EVERY P as ∧ fits s as ⇒
    (fits t as ∧ asked t as = asked s as ∧
     ∃s' t'. follow s as = SOME s' ∧ follow t as = SOME t' ∧
             prune P exact s' t') ∨
    (¬exact ∧
     ∃n. n < LENGTH as ∧ fits t (TAKE n as) ∧
         follow t (TAKE n as) = SOME (Ret OutOfMemory))
Proof
  Induct
  >- rw[fits_def, follow_def, asked_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `s` >> gvs[fits_def] >>
  qpat_x_assum `prune _ _ _ _` mp_tac >>
  simp[Once prune_cases] >> strip_tac >> gvs[]
  >- (disj2_tac >> qexists_tac `0` >> simp[fits_def, follow_def]) >>
  Cases_on `h` >> gvs[fits_def, follow_def, asked_def] >>
  rename1 `P (INR y)` >>
  first_x_assum (qspec_then `INR y` mp_tac) >> simp[] >> strip_tac >>
  last_x_assum drule >> simp[] >> strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `SUC n` >> simp[fits_def, follow_def]
QED

Theorem prune_splice:
  ∀as s t s' u.
    prune P exact s t ∧ EVERY P as ∧ follow s as = SOME s' ∧
    prune P exact s' u ⇒
    prune P exact s (splice t as u)
Proof
  Induct
  >- (rw[follow_def, splice_def] >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `s` >> gvs[follow_def] >>
  qpat_x_assum `prune _ _ (Vis _ _) _` mp_tac >>
  simp[Once prune_cases] >> strip_tac >> gvs[splice_def]
  >- simp[Once prune_cases] >>
  simp[Once prune_cases] >> rw[] >>
  last_x_assum irule >> simp[] >>
  goal_assum $ drule_at Any >> simp[]
QED

(* ---------- the machine side: replies delivered to a machine state ---------- *)

(* one reply delivered to a machine that is paused at (or will run to) an FFI
   call: the machine configuration in which it resumes *)
Definition deliver_def:
  deliver cfg (y:word8 list) =
    case target_itreeSem$eval cfg of
    | Vis' e g => if LENGTH y = LENGTH (SND (SND e)) then SOME (g y) else NONE
    | _ => NONE
End

Definition replay_def:
  replay cfg [] = SOME cfg ∧
  replay cfg (y::ys) =
    case deliver cfg y of
    | NONE => NONE
    | SOME cfg' => replay cfg' ys
End

Theorem machine_sem_itree_alt:
  machine_sem_itree cfg =
    case target_itreeSem$eval cfg of
    | Ret' r => Ret r
    | Div' => Div
    | Vis' e f =>
        Vis e (λa.
          case a of
          | INL x => Ret (FinalFFI e x)
          | INR y =>
              if LENGTH y = LENGTH (SND (SND e)) then machine_sem_itree (f y)
              else Ret (FinalFFI e FFI_failed))
Proof
  PairCases_on `cfg` >> simp[Once machine_sem_itree] >>
  CASE_TAC >> simp[] >>
  PairCases_on `e` >> simp[FUN_EQ_THM] >> rw[] >>
  CASE_TAC >> simp[] >> rw[] >> gvs[]
QED

Theorem machine_sem_itree_Ret:
  machine_sem_itree cfg = Ret r ⇒ target_itreeSem$eval cfg = Ret' r
Proof
  simp[Once machine_sem_itree_alt] >> CASE_TAC >> simp[]
QED

Theorem fits_machine_replay:
  ∀ys cfg.
    fits (machine_sem_itree cfg) (MAP INR ys) ⇔ ∃cfg'. replay cfg ys = SOME cfg'
Proof
  Induct >> rw[fits_def, replay_def] >>
  simp[Once machine_sem_itree_alt, deliver_def] >>
  CASE_TAC >> simp[fits_def] >> rw[] >> gvs[]
QED

Theorem follow_machine_replay:
  ∀ys cfg cfg'.
    replay cfg ys = SOME cfg' ⇒
    follow (machine_sem_itree cfg) (MAP INR ys) = SOME (machine_sem_itree cfg')
Proof
  Induct >> rw[follow_def, replay_def] >>
  gvs[AllCaseEqs(), deliver_def] >>
  simp[Once machine_sem_itree_alt, follow_def]
QED

(* ---------- the source side: a residual is a small-step state ---------- *)

(* After at least one reply the source residual is the itree of a concrete
   first-order small-step state: store, stamps, environment, and an explicit
   continuation stack.  That state is the image. *)
Theorem interp_shape:
  (∃r. interp benv d = Ret r) ∨ interp benv d = Div ∨
  ∃e k. interp benv d = Vis e k ∧
    ∀y. LENGTH y = LENGTH (SND (SND e)) ⇒
      ∃dst env cs locs p dcs.
        k (INR y) =
          interp benv
            (Dstep dst (ExpVal env (Val (Conv NONE [])) cs locs p) dcs)
Proof
  assume_tac (Q.INST [`env`|->`benv`,`e`|->`d`] interp) >>
  Cases_on `step_until_halt benv d` >> gvs[] >>
  PairCases_on `p` >> gvs[] >> rw[] >> metis_tac[]
QED

Theorem follow_interp_image:
  ∀as a benv d.
    fits (interp benv d) (a::as) ⇒
    ∃dst env cs locs p dcs.
      follow (interp benv d) (a::as) =
        SOME (interp benv
                (Dstep dst (ExpVal env (Val (Conv NONE [])) cs locs p) dcs))
Proof
  Induct >> rpt gen_tac >>
  strip_assume_tac interp_shape >> gvs[fits_def, follow_def] >>
  Cases_on `a` >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[] >>
  metis_tac[]
QED

(* ---------- T1 ---------- *)

(* ms is a machine state of mc in which some compilation of prog is loaded *)
Definition loaded_def:
  loaded prog (mc:('a,'b,'c) machine_config) (ms:'b) ⇔
    ∃asm_conf c bytes bitmaps c' cbspace data_sp.
      compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
      backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
      mc_init_ok asm_conf c mc ∧
      installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
        (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms
End

Theorem loaded_prune:
  safe_itree (inr P) (itree_semantics prog) ∧ loaded prog mc ms ⇒
  prune (inr P) F (itree_semantics prog) (machine_sem_itree (mc,ms))
Proof
  rw[loaded_def] >> irule itree_compile_correct >> simp[] >>
  rpt $ goal_assum $ drule_at Any
QED

Theorem EVERY_inr[local]:
  EVERY (inr P) (MAP INR rs) ⇔ EVERY P rs
Proof
  Induct_on `rs` >> rw[]
QED

(* A machine that got through the replies rs: the source has that path, and
   the machine's remaining behaviour prunes the source residual. *)
Theorem prune_paused:
  prune (inr P) F src (machine_sem_itree cfg0) ∧
  EVERY P rs ∧ replay cfg0 rs = SOME cfg ⇒
  ∃img.
    fits src (MAP INR rs) ∧ follow src (MAP INR rs) = SOME img ∧
    prune (inr P) F img (machine_sem_itree cfg) ∧
    asked src (MAP INR rs) = asked (machine_sem_itree cfg0) (MAP INR rs)
Proof
  strip_tac >>
  `fits (machine_sem_itree cfg0) (MAP INR rs)` by simp[fits_machine_replay] >>
  first_assum (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_target)) >>
  disch_then (drule_at (Pos last)) >>
  impl_tac >- simp[EVERY_inr] >> strip_tac >>
  drule follow_machine_replay >> strip_tac >> gvs[]
QED

(* A machine started on a path the source has: it gets through, or it runs
   out of memory on the way. *)
Theorem prune_resume:
  prune (inr P) F src (machine_sem_itree cfg0) ∧
  EVERY P rs ∧ fits src (MAP INR rs) ∧ follow src (MAP INR rs) = SOME img ⇒
  (∃cfg.
     replay cfg0 rs = SOME cfg ∧
     prune (inr P) F img (machine_sem_itree cfg) ∧
     asked (machine_sem_itree cfg0) (MAP INR rs) = asked src (MAP INR rs)) ∨
  (∃n cfg.
     n < LENGTH rs ∧ replay cfg0 (TAKE n rs) = SOME cfg ∧
     target_itreeSem$eval cfg = Ret' OutOfMemory)
Proof
  strip_tac >>
  first_assum (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_source)) >>
  disch_then (drule_at (Pos last)) >>
  impl_tac >- simp[EVERY_inr] >> strip_tac
  >- (
    disj1_tac >> gvs[fits_machine_replay] >>
    drule follow_machine_replay >> strip_tac >> gvs[]) >>
  disj2_tac >> gvs[GSYM MAP_TAKE, fits_machine_replay] >>
  qexists_tac `n` >> simp[] >>
  drule follow_machine_replay >> strip_tac >>
  irule machine_sem_itree_Ret >> gvs[]
QED

(* T1 for any source tree that both machines prune.  The two machine types
   are independent: A and B may be different architectures. *)
Theorem resume_by_replay_gen:
  prune (inr P) F src (machine_sem_itree cfgA0) ∧
  prune (inr P) F src (machine_sem_itree cfgB0) ∧
  EVERY P rs ∧ replay cfgA0 rs = SOME cfgA ⇒
  ∃img.
    follow src (MAP INR rs) = SOME img ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    ((∃cfgB.
        replay cfgB0 rs = SOME cfgB ∧
        prune (inr P) F img (machine_sem_itree cfgB) ∧
        asked (machine_sem_itree cfgB0) (MAP INR rs) =
        asked (machine_sem_itree cfgA0) (MAP INR rs)) ∨
     (∃n cfg.
        n < LENGTH rs ∧ replay cfgB0 (TAKE n rs) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >>
  drule_at (Pos last) (GEN_ALL prune_paused) >>
  disch_then (qspecl_then [`src`,`P`] mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `img` >> simp[] >>
  qpat_x_assum `prune _ _ src (machine_sem_itree cfgB0)`
    (mp_then (Pos hd) mp_tac (GEN_ALL prune_resume)) >>
  disch_then (drule_at (Pos last)) >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem resume_by_replay:
  safe_itree (inr P) (itree_semantics prog) ∧
  loaded prog mcA msA ∧ loaded prog mcB msB ∧
  EVERY P rs ∧ replay (mcA,msA) rs = SOME cfgA ⇒
  ∃img.
    follow (itree_semantics prog) (MAP INR rs) = SOME img ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    ((∃cfgB.
        replay (mcB,msB) rs = SOME cfgB ∧
        prune (inr P) F img (machine_sem_itree cfgB) ∧
        asked (machine_sem_itree (mcB,msB)) (MAP INR rs) =
        asked (machine_sem_itree (mcA,msA)) (MAP INR rs)) ∨
     (∃n cfg.
        n < LENGTH rs ∧ replay (mcB,msB) (TAKE n rs) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >> irule resume_by_replay_gen >> simp[] >>
  conj_tac >> irule loaded_prune >> simp[]
QED

Theorem replay_APPEND:
  ∀xs ys c c'. replay c xs = SOME c' ⇒ replay c (xs ++ ys) = replay c' ys
Proof
  Induct >> rw[replay_def] >> gvs[AllCaseEqs()]
QED

(* Migration: the behaviour of "A until the pause, then B" is a pruning of
   the one source tree. *)
Theorem migration_prunes_source:
  prune (inr P) F src (machine_sem_itree cfgA0) ∧
  prune (inr P) F src (machine_sem_itree cfgB0) ∧
  EVERY P rs ∧ replay cfgA0 rs = SOME cfgA ∧ replay cfgB0 rs = SOME cfgB ⇒
  prune (inr P) F src
    (splice (machine_sem_itree cfgA0) (MAP INR rs) (machine_sem_itree cfgB))
Proof
  strip_tac >>
  drule_all resume_by_replay_gen >> strip_tac >> gvs[]
  >- (
    irule prune_splice >> simp[EVERY_inr] >>
    goal_assum drule >> simp[]) >>
  (* B cannot both finish the replay and run out of memory inside it *)
  `rs = TAKE n rs ++ DROP n rs` by simp[] >>
  qpat_x_assum `replay cfgB0 rs = _` mp_tac >>
  pop_assum SUBST1_TAC >>
  drule replay_APPEND >> disch_then (fn th => simp[th]) >>
  Cases_on `DROP n rs` >> gvs[DROP_NIL, replay_def, deliver_def]
QED

(* The image is a first-order source state. *)
Theorem resume_image_is_state:
  rs ≠ [] ∧ fits (itree_semantics prog) (MAP INR rs) ⇒
  ∃dst env cs locs p dcs.
    follow (itree_semantics prog) (MAP INR rs) =
      SOME (interp start_env
              (Dstep dst (ExpVal env (Val (Conv NONE [])) cs locs p) dcs))
Proof
  Cases_on `rs` >> rw[itree_semantics_def] >>
  drule follow_interp_image >> simp[]
QED
