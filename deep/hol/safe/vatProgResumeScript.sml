(*
  Resume by replay for the shipped vat program, with no hypothesis about the
  program: it is type-safe (vatSafe) and follows the journaling discipline
  (vatLoop), so the replayed answer list exists and is determined by the live
  one (vatReplay).

  Machine A ran live, was given the replies ra, and is paused.  ra is a
  journalled run ra1 followed by at most two replies ra2 (A was stopped after
  being told the journal is exhausted and before journalling the live input).
  Machine B, of any architecture, started from its initial state and given
  the journal replies rb, either runs out of memory on the way or pauses in a
  state whose remaining behaviour prunes the source residual img after ra1;
  and if ra2 is empty A's own remaining behaviour prunes that same img.
*)
Theory vatProgResume
Ancestors
  itree itreeResidual itree_semantics target_itreeSem target_itreeProps
  backendProof backend_itreeProof resumeReplay vatProg vatShim vatNode
  vatLoop vatSafe vatReplay
Libs
  preamble

Theorem inr_K_T:
  SUM_ALL (K T) (K T) = K T
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem EVERY_K_T[local]:
  ∀l. EVERY (K T) l
Proof
  Induct >> simp[]
QED

val KT = ``K T : word8 list -> bool``;
val P = ``P : word8 list -> bool``;

Theorem prune_paused_KT[local] =
  SRULE [inr_K_T, EVERY_K_T] (INST [P |-> KT] prune_paused);

Theorem prune_resume_KT[local] =
  SRULE [inr_K_T, EVERY_K_T] (INST [P |-> KT] prune_resume);

(* for any tree that follows the journaling discipline and that both
   machines prune *)
Theorem vat_tree_resume:
  vat_tree src ∧
  prune (K T) F src
    (machine_sem_itree (cfgA0:('a,'b,'c) machine_config # 'b)) ∧
  prune (K T) F src
    (machine_sem_itree (cfgB0:('d,'e,'f) machine_config # 'e)) ∧
  replay cfgA0 ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep src (MAP INR ra1) (MAP INR rb) j ∧
    journal_of src (MAP INR ra1) = j ∧
    journal_read src (MAP INR rb) = MAP INR j ∧
    follow src (MAP INR ra1) = SOME img ∧
    follow src (MAP INR rb) = SOME img ∧
    stopped img (MAP INR ra2) ∧
    (ra2 = [] ⇒ prune (K T) F img (machine_sem_itree cfgA)) ∧
    ((∃cfgB.
        replay cfgB0 rb = SOME cfgB ∧
        prune (K T) F img (machine_sem_itree cfgB)) ∨
     (∃n cfg.
        n < LENGTH rb ∧ replay cfgB0 (TAKE n rb) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >>
  qispl_then [`src`,`ra`,`cfgA0`,`cfgA`] mp_tac
    (Q.GENL [`src`,`rs`,`cfg0`,`cfg`] prune_paused_KT) >>
  simp[] >> strip_tac >>
  drule_all vrep_total >> strip_tac >>
  qpat_x_assum `MAP INR ra = _`
    (strip_assume_tac o SRULE [MAP_EQ_APPEND]) >> gvs[] >>
  imp_res_tac vrep_replies >> gvs[] >>
  rename1 `vrep src (MAP INR ra1) (MAP INR rb) _` >>
  rename1 `stopped t' (MAP INR ra2)` >>
  qexistsl_tac [`ra1`,`ra2`,`rb`] >> simp[] >>
  qpat_assum `vrep _ _ _ _` (mp_tac o MATCH_MP vrep_sound) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `follow src (MAP INR rb) = SOME t'` by metis_tac[] >>
  `ra2 = [] ⇒ img = t'` by (strip_tac >> gvs[]) >>
  qispl_then [`src`,`rb`,`t'`,`cfgB0`] mp_tac
    (Q.GENL [`src`,`rs`,`img`,`cfg0`] prune_resume_KT) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `journal_of _ _ = _` (fn th => REWRITE_TAC [th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (disj1_tac >> qexists_tac `cfg` >> conj_tac >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (disj2_tac >> qexistsl_tac [`n`,`cfg`] >> rpt conj_tac >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  metis_tac[]
QED

Theorem vat_prog_prune:
  loaded vat_prog mc ms ⇒
  prune (K T) F (itree_semantics vat_prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `prune (inr (K T)) F (itree_semantics vat_prog) (machine_sem_itree (mc,ms))`
    by (irule loaded_prune >> simp[vat_prog_safe]) >>
  gvs[inr_K_T]
QED

Theorem vat_prog_resume:
  loaded vat_prog (mcA:('a,'b,'c) machine_config) msA ∧
  loaded vat_prog (mcB:('d,'e,'f) machine_config) msB ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics vat_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics vat_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics vat_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics vat_prog) (MAP INR ra1) = SOME img ∧
    follow (itree_semantics vat_prog) (MAP INR rb) = SOME img ∧
    stopped img (MAP INR ra2) ∧
    (ra2 = [] ⇒ prune (K T) F img (machine_sem_itree cfgA)) ∧
    ((∃cfgB.
        replay (mcB,msB) rb = SOME cfgB ∧
        prune (K T) F img (machine_sem_itree cfgB)) ∨
     (∃n cfg.
        n < LENGTH rb ∧ replay (mcB,msB) (TAKE n rb) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >> imp_res_tac vat_prog_prune >>
  qispl_then [`itree_semantics vat_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`]
    mp_tac (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  impl_tac >- simp[vat_prog_vat_tree] >>
  disch_then ACCEPT_TAC
QED
