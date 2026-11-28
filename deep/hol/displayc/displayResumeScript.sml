(*
  Kill and resume for the display binaries that run.

  Machine A ran the arm8 code live (the laptop in deep/display/DEMO.md),
  was given the FFI replies ra, and was stopped.  Machine B runs the x64
  code from its initial state on the journal.  Both are the outputs of the
  in-logic compiler on display_prog.  What is assumed is about the loader
  and the hardware only: the machine configurations are arm8 and x64 ones
  and the bytes are installed.

  display_arm8_x64_resume is vatProgResume's vat_tree_resume at this
  program: B either runs out of memory during replay, or pauses in a state
  whose remaining behaviour prunes the source residual img that A's
  journalled run reached; and by display_vat_frame that residual is the
  host of dturn at the display state the journal determines.
*)
Theory displayResume
Ancestors
  itree itreeResidual itree_semantics target_itreeSem target_itreeProps
  backendProof backend_itreeProof resumeReplay vatNode vatReplay
  vatProgResume x64_configProof arm8_configProof
  displayProg displayType displayCompileX64 displayCompileArm8
Libs
  preamble

Theorem display_x64_loaded:
  is_x64_machine_config mc ∧
  installed display_x64_code cbspace display_x64_data data_sp
    display_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config display_x64_oracle).stack_conf.reg_names)
    mc display_x64_info.lab_conf.shmem_extra ms ⇒
  loaded display_prog mc ms
Proof
  strip_tac >> drule display_x64_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`x64_config`,
                `set_oracle x64_backend_config display_x64_oracle`,
                `display_x64_code`,`display_x64_data`,`display_x64_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem display_arm8_loaded:
  is_arm8_machine_config mc ∧
  installed display_arm8_code cbspace display_arm8_data data_sp
    display_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config display_arm8_oracle).stack_conf.reg_names)
    mc display_arm8_info.lab_conf.shmem_extra ms ⇒
  loaded display_prog mc ms
Proof
  strip_tac >> drule display_arm8_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`arm8_config`,
                `set_oracle arm8_backend_config display_arm8_oracle`,
                `display_arm8_code`,`display_arm8_data`,`display_arm8_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem display_prog_prune:
  loaded display_prog mc ms ⇒
  prune (K T) F (itree_semantics display_prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `prune (inr (K T)) F (itree_semantics display_prog)
     (machine_sem_itree (mc,ms))`
    by (irule loaded_prune >> simp[display_prog_safe]) >>
  gvs[inr_K_T]
QED

Theorem display_arm8_x64_resume:
  is_arm8_machine_config mcA ∧
  installed display_arm8_code cbspaceA display_arm8_data data_spA
    display_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config display_arm8_oracle).stack_conf.reg_names)
    mcA display_arm8_info.lab_conf.shmem_extra msA ∧
  is_x64_machine_config mcB ∧
  installed display_x64_code cbspaceB display_x64_data data_spB
    display_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config display_x64_oracle).stack_conf.reg_names)
    mcB display_x64_info.lab_conf.shmem_extra msB ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics display_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics display_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics display_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics display_prog) (MAP INR ra1) = SOME img ∧
    follow (itree_semantics display_prog) (MAP INR rb) = SOME img ∧
    stopped img (MAP INR ra2) ∧
    (ra2 = [] ⇒ prune (K T) F img (machine_sem_itree cfgA)) ∧
    ((∃cfgB.
        replay (mcB,msB) rb = SOME cfgB ∧
        prune (K T) F img (machine_sem_itree cfgB)) ∨
     (∃n cfg.
        n < LENGTH rb ∧ replay (mcB,msB) (TAKE n rb) = SOME cfg ∧
        target_itreeSem$eval cfg = Ret' OutOfMemory))
Proof
  strip_tac >>
  drule_all display_arm8_loaded >> drule_all display_x64_loaded >>
  rpt strip_tac >>
  imp_res_tac display_prog_prune >>
  qispl_then [`itree_semantics display_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`]
    mp_tac (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  impl_tac >- simp[display_prog_vat_tree] >>
  disch_then ACCEPT_TAC
QED
