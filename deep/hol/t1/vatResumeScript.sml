(*
  Resume by replay for programs that take their inputs through the CakeML
  journaling shim: machine A ran live and journalled; machine B starts from
  its initial state and reads the journal.  Both end in machine states whose
  remaining behaviour prunes one and the same source residual.
*)
Theory vatResume
Ancestors
  itree itreeResidual itree_semantics itree_semanticsProps vatProg vatShim
  target_itreeSem target_itreeProps backendProof backend_itreeProof
  resumeReplay
Libs
  preamble

Theorem EVERY_inr[local]:
  EVERY (inr P) (MAP INR rs) ⇔ EVERY P rs
Proof
  Induct_on `rs` >> rw[]
QED

Theorem vat_resume_gen:
  prune (inr P) F src (machine_sem_itree cfgA0) ∧
  prune (inr P) F src (machine_sem_itree cfgB0) ∧
  replays benv src (MAP INR ra) (MAP INR rb) j ∧
  EVERY P ra ∧ EVERY P rb ∧ replay cfgA0 ra = SOME cfgA ⇒
  ∃img.
    follow src (MAP INR ra) = SOME img ∧
    follow src (MAP INR rb) = SOME img ∧
    journal_written src (MAP INR ra) = j ∧
    journal_read src (MAP INR rb) = MAP INR j ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    ((∃cfgB.
        replay cfgB0 rb = SOME cfgB ∧
        prune (inr P) F img (machine_sem_itree cfgB)) ∨
     (∃n cfg.
        n < LENGTH rb ∧ replay cfgB0 (TAKE n rb) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >>
  drule_all prune_paused >> strip_tac >>
  drule replays_follow >> strip_tac >> gvs[] >>
  qspecl_then [`src`,`rb`,`img`,`cfgB0`,`P`] mp_tac
    (Q.GENL [`src`,`rs`,`img`,`cfg0`,`P`] prune_resume) >>
  simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem vat_resume:
  safe_itree (inr P) (itree_semantics prog) ∧
  loaded prog mcA msA ∧ loaded prog mcB msB ∧
  replays start_env (itree_semantics prog) (MAP INR ra) (MAP INR rb) j ∧
  EVERY P ra ∧ EVERY P rb ∧ replay (mcA,msA) ra = SOME cfgA ⇒
  ∃img.
    follow (itree_semantics prog) (MAP INR ra) = SOME img ∧
    follow (itree_semantics prog) (MAP INR rb) = SOME img ∧
    journal_written (itree_semantics prog) (MAP INR ra) = j ∧
    journal_read (itree_semantics prog) (MAP INR rb) = MAP INR j ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    ((∃cfgB.
        replay (mcB,msB) rb = SOME cfgB ∧
        prune (inr P) F img (machine_sem_itree cfgB)) ∨
     (∃n cfg.
        n < LENGTH rb ∧ replay (mcB,msB) (TAKE n rb) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >>
  `prune (inr P) F (itree_semantics prog) (machine_sem_itree (mcA,msA)) ∧
   prune (inr P) F (itree_semantics prog) (machine_sem_itree (mcB,msB))` by
    (conj_tac >> irule loaded_prune >> simp[]) >>
  mp_tac (Q.GENL [`cfgA0`,`cfgB0`,`src`,`benv`] vat_resume_gen
          |> Q.ISPECL [`(mcA,msA):('a,'b,'c) machine_config # 'b`,
                       `(mcB,msB):('d,'e,'f) machine_config # 'e`,
                       `itree_semantics prog`, `start_env`]) >>
  simp[]
QED
