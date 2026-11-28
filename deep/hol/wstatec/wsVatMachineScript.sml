(*
  The worker vat at machine level, for the two compiled binaries.

  ws_vat_x64_serves / ws_vat_arm8_serves: the interaction tree of the machine
  code is a pruning of a tree that is the journaling vat whose resident is
  the worker (it may stop early with OutOfMemory, and does nothing else that
  the vat does not do).

  ws_vat_x64_arm8_resume: vatProgResume's resume by replay for this program,
  machine A running the x64 code and machine B the arm8 code.

  What is left as hypotheses is about the loader and the hardware: the
  machine configurations are x64 and arm8 ones, and the bytes are installed.
*)
Theory wsVatMachine
Ancestors
  itree itreeResidual itree_semantics target_itreeSem target_itreeProps
  backendProof backend_itreeProof resumeReplay vatProg vatShim vatReplay
  vatProgResume x64_configProof arm8_configProof
  wsVat wsVatType wsVatCompileX64 wsVatCompileArm8
Libs
  preamble

Theorem ws_vat_x64_loaded:
  is_x64_machine_config mc ∧
  installed ws_vat_x64_code cbspace ws_vat_x64_data data_sp
    ws_vat_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config ws_vat_x64_oracle).stack_conf.reg_names)
    mc ws_vat_x64_info.lab_conf.shmem_extra ms ⇒
  loaded ws_vat_prog mc ms
Proof
  strip_tac >> drule ws_vat_x64_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`x64_config`,
                `set_oracle x64_backend_config ws_vat_x64_oracle`,
                `ws_vat_x64_code`,`ws_vat_x64_data`,`ws_vat_x64_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem ws_vat_arm8_loaded:
  is_arm8_machine_config mc ∧
  installed ws_vat_arm8_code cbspace ws_vat_arm8_data data_sp
    ws_vat_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config ws_vat_arm8_oracle).stack_conf.reg_names)
    mc ws_vat_arm8_info.lab_conf.shmem_extra ms ⇒
  loaded ws_vat_prog mc ms
Proof
  strip_tac >> drule ws_vat_arm8_loadable >> strip_tac >>
  simp[loaded_def] >>
  qexistsl_tac [`arm8_config`,
                `set_oracle arm8_backend_config ws_vat_arm8_oracle`,
                `ws_vat_arm8_code`,`ws_vat_arm8_data`,`ws_vat_arm8_info`,
                `cbspace`,`data_sp`] >>
  simp[]
QED

Theorem ws_vat_prune:
  loaded ws_vat_prog mc ms ⇒
  prune (K T) F (itree_semantics ws_vat_prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `prune (inr (K T)) F (itree_semantics ws_vat_prog) (machine_sem_itree (mc,ms))`
    by (irule loaded_prune >> simp[ws_vat_prog_safe]) >>
  gvs[inr_K_T]
QED

Theorem ws_vat_x64_serves:
  is_x64_machine_config mc ∧
  installed ws_vat_x64_code cbspace ws_vat_x64_data data_sp
    ws_vat_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config ws_vat_x64_oracle).stack_conf.reg_names)
    mc ws_vat_x64_info.lab_conf.shmem_extra ms ⇒
  ∃t. host_tree wres_turn_str wres_init_st wres_boot t ∧
      prune (K T) F t (machine_sem_itree (mc,ms))
Proof
  strip_tac >> drule_all ws_vat_x64_loaded >> strip_tac >>
  drule ws_vat_prune >> metis_tac[ws_vat_host_tree]
QED

Theorem ws_vat_arm8_serves:
  is_arm8_machine_config mc ∧
  installed ws_vat_arm8_code cbspace ws_vat_arm8_data data_sp
    ws_vat_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config ws_vat_arm8_oracle).stack_conf.reg_names)
    mc ws_vat_arm8_info.lab_conf.shmem_extra ms ⇒
  ∃t. host_tree wres_turn_str wres_init_st wres_boot t ∧
      prune (K T) F t (machine_sem_itree (mc,ms))
Proof
  strip_tac >> drule_all ws_vat_arm8_loaded >> strip_tac >>
  drule ws_vat_prune >> metis_tac[ws_vat_host_tree]
QED

(* Resume by replay across the two instruction sets, for the worker. *)
Theorem ws_vat_x64_arm8_resume:
  is_x64_machine_config mcA ∧
  installed ws_vat_x64_code cbspaceA ws_vat_x64_data data_spA
    ws_vat_x64_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle x64_backend_config ws_vat_x64_oracle).stack_conf.reg_names)
    mcA ws_vat_x64_info.lab_conf.shmem_extra msA ∧
  is_arm8_machine_config mcB ∧
  installed ws_vat_arm8_code cbspaceB ws_vat_arm8_data data_spB
    ws_vat_arm8_info.lab_conf.ffi_names
    (heap_regs
       (set_oracle arm8_backend_config ws_vat_arm8_oracle).stack_conf.reg_names)
    mcB ws_vat_arm8_info.lab_conf.shmem_extra msB ∧
  replay (mcA,msA) ra = SOME cfgA ⇒
  ∃ra1 ra2 rb j img.
    ra = ra1 ++ ra2 ∧ LENGTH ra2 ≤ 2 ∧
    vrep (itree_semantics ws_vat_prog) (MAP INR ra1) (MAP INR rb) j ∧
    journal_of (itree_semantics ws_vat_prog) (MAP INR ra1) = j ∧
    journal_read (itree_semantics ws_vat_prog) (MAP INR rb) = MAP INR j ∧
    follow (itree_semantics ws_vat_prog) (MAP INR ra1) = SOME img ∧
    follow (itree_semantics ws_vat_prog) (MAP INR rb) = SOME img ∧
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
  drule_all ws_vat_x64_loaded >> drule_all ws_vat_arm8_loaded >>
  rpt strip_tac >>
  imp_res_tac ws_vat_prune >>
  qispl_then [`itree_semantics ws_vat_prog`,`(mcA,msA)`,`(mcB,msB)`,`ra`,`cfgA`] mp_tac
    (Q.GENL [`src`,`cfgA0`,`cfgB0`,`ra`,`cfgA`] vat_tree_resume) >>
  impl_tac >- simp[ws_vat_vat_tree] >>
  disch_then ACCEPT_TAC
QED
