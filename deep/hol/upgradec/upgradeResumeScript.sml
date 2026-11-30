(*
  Kill and resume across machines for the binaries that replace running
  code.  Machine A ran the arm8 code of the upgraded counter (or keeper),
  started on the journal the old binary wrote, was given the FFI replies
  ra, and was stopped; machine B runs the x64 code of the same program from
  its initial state on the journal.  Both are the outputs of the in-logic
  compiler.  What is assumed is about the loader and the hardware only.

  These are vatProgResume's vat_tree_resume at these programs: B either
  runs out of memory during replay, or pauses in a state whose remaining
  behaviour prunes the source residual img that A's journalled run reached.
  With upgradeRun's counter_upgrade_run that residual is the host of the
  new code in the state the new code reaches: the upgrade survives the
  move.
*)
Theory upgradeResume
Ancestors
  itree itreeResidual itree_semantics target_itreeSem target_itreeProps
  backendProof backend_itreeProof resumeReplay vatNode vatReplay
  vatProgResume x64_configProof arm8_configProof
  counterUProg counterUType counterUCompileX64 counterUCompileArm8
  keeperUProg keeperUType keeperUCompileX64 keeperUCompileArm8
Libs
  preamble

Theorem counterU_x64_loaded:
  is_x64_machine_config mc ∧
  installed counterU_x64_code cbspace counterU_x64_data data_sp
    counterU_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config counterU_x64_oracle).stack_conf.reg_names)
    mc counterU_x64_info.lab_conf.shmem_extra ms ⇒
  loaded counterU_prog mc ms
Proof
  strip_tac >> drule counterU_x64_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`x64_config`,
                `set_oracle x64_backend_config counterU_x64_oracle`,
                `counterU_x64_code`,`counterU_x64_data`,`counterU_x64_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem counterU_arm8_loaded:
  is_arm8_machine_config mc ∧
  installed counterU_arm8_code cbspace counterU_arm8_data data_sp
    counterU_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config counterU_arm8_oracle).stack_conf.reg_names)
    mc counterU_arm8_info.lab_conf.shmem_extra ms ⇒
  loaded counterU_prog mc ms
Proof
  strip_tac >> drule counterU_arm8_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`arm8_config`,
                `set_oracle arm8_backend_config counterU_arm8_oracle`,
                `counterU_arm8_code`,`counterU_arm8_data`,`counterU_arm8_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem counterU_prog_prune:
  loaded counterU_prog mc ms ⇒
  prune (K T) F (itree_semantics counterU_prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `prune (inr (K T)) F (itree_semantics counterU_prog)
     (machine_sem_itree (mc,ms))`
    by (irule loaded_prune >> simp[counterU_prog_safe]) >>
  gvs[inr_K_T]
QED

Theorem counterU_arm8_x64_resume:
  is_arm8_machine_config mcA ∧
  installed counterU_arm8_code cbspaceA counterU_arm8_data data_spA
    counterU_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config counterU_arm8_oracle).stack_conf.reg_names)
    mcA counterU_arm8_info.lab_conf.shmem_extra msA ∧
  is_x64_machine_config mcB ∧
  installed counterU_x64_code cbspaceB counterU_x64_data data_spB
    counterU_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config counterU_x64_oracle).stack_conf.reg_names)
    mcB counterU_x64_info.lab_conf.shmem_extra msB ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics counterU_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics counterU_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics counterU_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics counterU_prog) (MAP INR ra1) = SOME img ∧
    follow (itree_semantics counterU_prog) (MAP INR rb) = SOME img ∧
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
  drule_all counterU_arm8_loaded >> drule_all counterU_x64_loaded >>
  rpt strip_tac >>
  imp_res_tac counterU_prog_prune >>
  qispl_then [`itree_semantics counterU_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`]
    mp_tac (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  impl_tac >- simp[counterU_prog_vat_tree] >>
  disch_then ACCEPT_TAC
QED

Theorem keeperU_x64_loaded:
  is_x64_machine_config mc ∧
  installed keeperU_x64_code cbspace keeperU_x64_data data_sp
    keeperU_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config keeperU_x64_oracle).stack_conf.reg_names)
    mc keeperU_x64_info.lab_conf.shmem_extra ms ⇒
  loaded keeperU_prog mc ms
Proof
  strip_tac >> drule keeperU_x64_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`x64_config`,
                `set_oracle x64_backend_config keeperU_x64_oracle`,
                `keeperU_x64_code`,`keeperU_x64_data`,`keeperU_x64_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem keeperU_arm8_loaded:
  is_arm8_machine_config mc ∧
  installed keeperU_arm8_code cbspace keeperU_arm8_data data_sp
    keeperU_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config keeperU_arm8_oracle).stack_conf.reg_names)
    mc keeperU_arm8_info.lab_conf.shmem_extra ms ⇒
  loaded keeperU_prog mc ms
Proof
  strip_tac >> drule keeperU_arm8_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`arm8_config`,
                `set_oracle arm8_backend_config keeperU_arm8_oracle`,
                `keeperU_arm8_code`,`keeperU_arm8_data`,`keeperU_arm8_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem keeperU_prog_prune:
  loaded keeperU_prog mc ms ⇒
  prune (K T) F (itree_semantics keeperU_prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `prune (inr (K T)) F (itree_semantics keeperU_prog)
     (machine_sem_itree (mc,ms))`
    by (irule loaded_prune >> simp[keeperU_prog_safe]) >>
  gvs[inr_K_T]
QED

Theorem keeperU_arm8_x64_resume:
  is_arm8_machine_config mcA ∧
  installed keeperU_arm8_code cbspaceA keeperU_arm8_data data_spA
    keeperU_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config keeperU_arm8_oracle).stack_conf.reg_names)
    mcA keeperU_arm8_info.lab_conf.shmem_extra msA ∧
  is_x64_machine_config mcB ∧
  installed keeperU_x64_code cbspaceB keeperU_x64_data data_spB
    keeperU_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config keeperU_x64_oracle).stack_conf.reg_names)
    mcB keeperU_x64_info.lab_conf.shmem_extra msB ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics keeperU_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics keeperU_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics keeperU_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics keeperU_prog) (MAP INR ra1) = SOME img ∧
    follow (itree_semantics keeperU_prog) (MAP INR rb) = SOME img ∧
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
  drule_all keeperU_arm8_loaded >> drule_all keeperU_x64_loaded >>
  rpt strip_tac >>
  imp_res_tac keeperU_prog_prune >>
  qispl_then [`itree_semantics keeperU_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`]
    mp_tac (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  impl_tac >- simp[keeperU_prog_vat_tree] >>
  disch_then ACCEPT_TAC
QED
