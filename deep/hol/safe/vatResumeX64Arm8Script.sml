(*
  vat_prog_resume for the two compiled binaries: machine A runs the x64 code
  and machine B the arm8 code that the in-logic compiler produced.  What is
  left as hypotheses is about the loader and the hardware: the machine
  configurations are x64 and arm8 ones, and the bytes are installed.
*)
Theory vatResumeX64Arm8
Ancestors
  itree itreeResidual itree_semantics target_itreeSem target_itreeProps
  backendProof backend_itreeProof resumeReplay vatProg vatShim vatReplay
  vatProgResume x64_configProof arm8_configProof vatCompileX64 vatCompileArm8
Libs
  preamble

Theorem vat_x64_loaded:
  is_x64_machine_config mc ∧
  installed vat_x64_code cbspace vat_x64_data data_sp
    vat_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config vat_x64_oracle).stack_conf.reg_names)
    mc vat_x64_info.lab_conf.shmem_extra ms ⇒
  loaded vat_prog mc ms
Proof
  strip_tac >> drule vat_x64_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`x64_config`,
                `set_oracle x64_backend_config vat_x64_oracle`,
                `vat_x64_code`,`vat_x64_data`,`vat_x64_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem vat_arm8_loaded:
  is_arm8_machine_config mc ∧
  installed vat_arm8_code cbspace vat_arm8_data data_sp
    vat_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config vat_arm8_oracle).stack_conf.reg_names)
    mc vat_arm8_info.lab_conf.shmem_extra ms ⇒
  loaded vat_prog mc ms
Proof
  strip_tac >> drule vat_arm8_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`arm8_config`,
                `set_oracle arm8_backend_config vat_arm8_oracle`,
                `vat_arm8_code`,`vat_arm8_data`,`vat_arm8_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem vat_x64_arm8_resume:
  is_x64_machine_config mcA ∧
  installed vat_x64_code cbspaceA vat_x64_data data_spA
    vat_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config vat_x64_oracle).stack_conf.reg_names)
    mcA vat_x64_info.lab_conf.shmem_extra msA ∧
  is_arm8_machine_config mcB ∧
  installed vat_arm8_code cbspaceB vat_arm8_data data_spB
    vat_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config vat_arm8_oracle).stack_conf.reg_names)
    mcB vat_arm8_info.lab_conf.shmem_extra msB ∧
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
  strip_tac >>
  drule_all vat_x64_loaded >> drule_all vat_arm8_loaded >>
  rpt strip_tac >>
  qispl_then [`mcA`,`msA`,`mcB`,`msB`,`ra`,`cfgA`] mp_tac
    (Q.GENL [`mcA`,`msA`,`mcB`,`msB`,`ra`,`cfgA`] vat_prog_resume) >>
  impl_tac >- simp[] >>
  disch_then ACCEPT_TAC
QED
