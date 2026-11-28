(*
  Out of memory during replay.

  resume_by_replay lets the replaying machine stop with OutOfMemory at any
  point, because upstream's itree_compile_correct gives `prune ... F`.  This
  theory says when that disjunct goes away:

    itree_compile_correct_exact   a program that is safe for space at the
                                  limits the machine starts with (upstream's
                                  is_safe_for_space, under every FFI oracle
                                  that respects the calling convention)
                                  gives `prune ... T`: the machine tree is the
                                  source tree, with no OutOfMemory leaf;
    exact_no_oom                  a machine with `prune ... T` never runs out
                                  of memory on a path of well-formed replies;
    resume_by_replay_exact        so B gets through whatever A got through,
                                  whether or not A was provisioned safely;
    vat_prog_resume_exact         the same for the shipped vat program and
                                  its journal.

  None of this bounds the memory of a program that is not safe for space at
  fixed limits, and the vat program is not: its resident state is a closure
  that every input extends.  See deep/OPEN.md item 5.
*)
Theory replaySpace
Ancestors
  itree itreeResidual itree_semantics itree_semanticsProps itree_semanticsEquiv
  alt_semantics target_itreeSem target_itreeProps semanticsProps primSemEnv
  backendProof backend_itreeProof
  resumeReplay vatProg vatNode vatLoop vatSafe vatReplay vatProgResume
Libs
  preamble

(* the compiler theorem at the interaction-tree level, without the licence
   to run out of memory *)
Theorem itree_compile_correct_exact:
  safe_itree (inr P) (itree_semantics prog) ∧
  compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
  backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
    (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms ∧
  (∀f:(ffi_outcome + word8 list) list ffi_state.
     ffi_respects_convention (inr P) (f.oracle, f.ffi_state) ⇒
     is_safe_for_space f asm_conf c prog (read_limits asm_conf c mc ms))
  ⇒ prune (inr P) T (itree_semantics prog) (machine_sem_itree (mc,ms))
Proof
  rw[] >>
  simp[Q.ISPEC `ARB:((ffi_outcome + word8 list) list) ffi_state` $
        GSYM itree_semantics_itree_of] >>
  irule oracle_IMP_itree_preservation >> simp[extend_with_resource_limit'_def] >>
  reverse conj_tac >- simp[prim_sem_env_eq] >>
  gen_tac >> strip_tac >>
  `(FST $ THE $ prim_sem_env f).eval_state = NONE` by simp[prim_sem_env_eq] >>
  conj_asm1_tac >> gvs[IN_DEF]
  >- (
    simp[itree_semantics, itree_semantics_itree_of] >>
    irule safe_itree_trace_prefix_Error >> simp[] >>
    goal_assum $ drule_at Any >> simp[EVAL ``prim_sem_env f``]
    ) >>
  first_x_assum drule >> strip_tac >>
  Cases_on `read_limits asm_conf c mc ms` >> gvs[] >>
  mp_tac (Q.INST [`ffi`|->`f`, `stack_limit`|->`q`, `heap_limit`|->`r`]
     (INST_TYPE [``:'ffi`` |-> ``:(ffi_outcome + word8 list) list``]
        (SRULE [LET_THM, UNCURRY, start_env]
           compile_correct_is_safe_for_space))) >>
  simp[]
QED

Theorem machine_OOM[local]:
  target_itreeSem$eval cfg = Ret' OutOfMemory ⇒
  machine_sem_itree cfg = Ret OutOfMemory
Proof
  strip_tac >> simp[Once machine_sem_itree_alt]
QED

Theorem EVERY_inr[local]:
  EVERY (inr P) (MAP INR rs) ⇔ EVERY P rs
Proof
  Induct_on `rs` >> rw[]
QED

Theorem exact_no_oom:
  prune (inr P) T src (machine_sem_itree cfg0) ∧
  EVERY P rs ∧ replay cfg0 rs = SOME cfg ⇒
  target_itreeSem$eval cfg ≠ Ret' OutOfMemory
Proof
  rpt strip_tac >>
  `fits (machine_sem_itree cfg0) (MAP INR rs)` by
    (simp[fits_machine_replay]) >>
  first_assum (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_target)) >>
  disch_then (qspec_then `MAP INR rs` mp_tac) >>
  simp[EVERY_inr] >> rpt strip_tac >>
  drule follow_machine_replay >> strip_tac >> gvs[] >>
  drule machine_OOM >> strip_tac >> gvs[] >>
  Cases_on `fits src (MAP INR rs)` >> simp[] >> rpt strip_tac >>
  pop_assum mp_tac >> simp[Once prune_cases]
QED

(* B is safe for space; A merely got through.  Then B gets through. *)
Theorem resume_by_replay_exact:
  prune (inr P) F src (machine_sem_itree cfgA0) ∧
  prune (inr P) T src (machine_sem_itree cfgB0) ∧
  EVERY P rs ∧ replay cfgA0 rs = SOME cfgA ⇒
  ∃img cfgB.
    follow src (MAP INR rs) = SOME img ∧
    prune (inr P) F img (machine_sem_itree cfgA) ∧
    replay cfgB0 rs = SOME cfgB ∧
    prune (inr P) T img (machine_sem_itree cfgB) ∧
    asked (machine_sem_itree cfgB0) (MAP INR rs) =
    asked (machine_sem_itree cfgA0) (MAP INR rs)
Proof
  strip_tac >>
  drule_all prune_paused >> strip_tac >>
  qexists_tac `img` >> simp[] >>
  qpat_x_assum `prune _ T _ _`
    (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_source)) >>
  disch_then (qspec_then `MAP INR rs` mp_tac) >>
  simp[EVERY_inr, fits_machine_replay] >> strip_tac >>
  drule follow_machine_replay >> strip_tac >> gvs[]
QED

Theorem prune_exact_weaken:
  ∀s t. prune P T s t ⇒ prune P F s t
Proof
  rpt strip_tac >> irule prune_coind >>
  qexists_tac `λe s t. ¬e ∧ prune P T s t` >> simp[] >>
  rpt gen_tac >> simp[Once prune_cases] >> strip_tac >> gvs[]
QED

Theorem EVERY_K_T[local]:
  ∀l. EVERY (K T) l
Proof
  Induct >> simp[]
QED

(* the shipped vat program on a machine B that is safe for space: B reads the
   journal to the end and pauses in the image, with no out-of-memory case.
   A needs no space assumption. *)
Theorem vat_prog_resume_exact:
  loaded vat_prog (mcA:('a,'b,'c) machine_config) msA ∧
  prune (K T) T (itree_semantics vat_prog)
    (machine_sem_itree ((mcB:('d,'e,'f) machine_config),msB)) ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img cfgB.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics vat_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics vat_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics vat_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics vat_prog) (MAP INR ra1) = SOME img ∧
    stopped img (MAP INR ra2) ∧
    replay (mcB,msB) rb = SOME cfgB ∧
    prune (K T) T img (machine_sem_itree cfgB)
Proof
  strip_tac >>
  `prune (K T) F (itree_semantics vat_prog) (machine_sem_itree (mcA,msA))` by
    (irule (SRULE [inr_K_T] (Q.INST [`P`|->`K T`] loaded_prune)) >>
     simp[vat_prog_safe]) >>
  drule prune_exact_weaken >> strip_tac >>
  qispl_then [`itree_semantics vat_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`]
    mp_tac (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  simp[vat_prog_vat_tree] >> strip_tac
  >- (
    qexistsl_tac [`ra1`,`ra2`,`rb`] >> simp[] >>
    qpat_x_assum `prune _ T _ _`
      (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_source)) >>
    disch_then (qspec_then `MAP INR rb` mp_tac) >>
    simp[EVERY_MAP, EVERY_K_T] >>
    impl_tac
    >- (drule follow_machine_replay >> strip_tac >>
        qpat_x_assum `prune _ F _ (machine_sem_itree (mcB,msB))`
          (mp_then (Pos hd) mp_tac (GEN_ALL prune_fits_target)) >>
        disch_then (qspec_then `MAP INR rb` mp_tac) >>
        simp[EVERY_MAP, EVERY_K_T, fits_machine_replay]) >>
    strip_tac >> drule follow_machine_replay >> strip_tac >> gvs[]) >>
  (* B cannot run out of memory: it is exact *)
  qspecl_then [`itree_semantics vat_prog`,`TAKE n rb`,`K T`,`(mcB,msB)`,`cfg`]
    mp_tac (Q.GENL [`src`,`rs`,`P`,`cfg0`,`cfg`] exact_no_oom) >>
  simp[inr_K_T, EVERY_K_T]
QED
