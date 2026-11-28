Theory conversionScriptTypedResume
Ancestors
  conversionScriptSource conversionScriptRefinement conversionScriptMap
  conversionScriptResume conversionScriptWire conversionScriptPacket
  conversionScriptMachine conversionSourceCode conversionSourceFrameErasure
  conversionSourceFrame conversionSource conversionScriptFrame list option pair sum arithmetic

(* Conversion preserves instruction count and relative jump offsets everywhere,
   including in a residual that no longer starts at a source expression. *)
Definition ctr_row_def[simp]:
  ctr_row (CSCAct ph op) = CSCAct ph (cst_action op) /\
  ctr_row (CSCGuard ph i v skip) = CSCGuard ph i v skip /\
  ctr_row (CSCJump skip) = CSCJump skip
End

Definition ctr_row_ok_def[simp]:
  ctr_row_ok (CSCAct ph op) = cst_action_ok op /\
  ctr_row_ok (CSCGuard ph i v skip) = T /\
  ctr_row_ok (CSCJump skip) = T
End

Theorem ctr_code:
  !p. csc_compile (csm_program cst_action p) = MAP ctr_row (csc_compile p) /\
      (EVERY ctr_row_ok (csc_compile p) <=> csm_program_ok cst_action_ok p)
Proof simp[csc_compile_layout] >> Induct >> simp[csc_layout_def,LET_THM]
QED

Definition ctr_ready_def:
  ctr_ready fs st = csm_state_ok cst_ok (λf. f.sdf_facts = fs) st
End

Theorem ctr_rebase:
  ctr_ready old st ==>
  ctr_ready fs ((sdf_rebase fs st) with cs_fuel := credit) /\
  csm_state cst_frame cst_action ((sdf_rebase fs st) with cs_fuel := credit) =
    (csm_state cst_frame cst_action st with cs_fuel := credit)
Proof
  Cases_on `st.cs_history` >>
  simp[ctr_ready_def,csm_state_ok_def,csm_state_def,sdf_rebase_def,sdf_attach_def,
       cst_ok_def,cst_frame_def]
QED

val ctr_action_law = MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO] csm_step) cst_workers;

Triviality ctr_act_step:
  ctr_ready fs st /\ cst_action_ok op /\
  cs_step sdf_retry_act ph op st = (status,next) ==>
  cs_step (csw_act fs) ph (cst_action op) (csm_state cst_frame cst_action st) =
    (csm_status cst_action status,csm_state cst_frame cst_action next) /\ ctr_ready fs next
Proof
  strip_tac >> mp_tac (Q.INST [`a` |-> `op`] ctr_action_law) >> gvs[ctr_ready_def]
QED

Triviality ctr_guard:
  ctr_ready fs st ==>
  cs_condition csw_read ph ix v (csm_state cst_frame cst_action st) =
  cs_condition sdf_read ph ix v st
Proof simp[ctr_ready_def] >> metis_tac[csm_guard,cst_workers]
QED

Triviality ctr_step:
  ctr_ready fs st /\ ctr_row_ok row /\ csc_step sdf_read sdf_retry_act row st = (n,status,next) ==>
  csc_step csw_read (csw_act fs) (ctr_row row) (csm_state cst_frame cst_action st) =
    (n,csm_status cst_action status,csm_state cst_frame cst_action next) /\ ctr_ready fs next
Proof
  Cases_on `row` >>
  simp[csc_step_def] >> rpt strip_tac >> gvs[] >>
  TRY (imp_res_tac ctr_act_step >> gvs[] >> NO_TAC) >>
  imp_res_tac ctr_guard >> Cases_on `cs_condition sdf_read c n' n0 st` >>
  gvs[] >> BasicProvers.every_case_tac >> gvs[]
QED

Triviality ctr_ok[simp]:
  csw_ok (csm_status cst_action status) = csw_ok status
Proof Cases_on `status` >> simp[csw_ok_def]
QED

Triviality ctr_drop:
  EVERY ctr_row_ok rows ==> EVERY ctr_row_ok (csw_drop k rows)
Proof map_every qid_spec_tac [`rows`,`k`] >> Induct >> Cases >> simp[csw_drop_def]
QED

Triviality ctr_induction:
  !rd act code st status next rest.
  rd = sdf_read /\ act = sdf_retry_act /\ EVERY ctr_row_ok code /\ ctr_ready fs st /\
  csw_drive rd act code st = (status,next,rest) ==>
    csw_drive csw_read (csw_act fs) (MAP ctr_row code) (csm_state cst_frame cst_action st) =
      (csm_status cst_action status,csm_state cst_frame cst_action next,MAP ctr_row rest) /\
    ctr_ready fs next
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def] >> strip_tac >> rpt strip_tac >> gvs[] >>
  Cases_on `csc_step sdf_read sdf_retry_act row st` >> Cases_on `r` >>
  imp_res_tac ctr_step >> Cases_on `csw_ok q'` >> gvs[Once csw_drive_def] >>
  imp_res_tac ctr_drop >> gvs[csw_drop_eq,MAP_DROP]
QED

Theorem ctr_drive:
  EVERY ctr_row_ok code /\ ctr_ready fs st /\
  csw_drive sdf_read sdf_retry_act code st = (status,next,rest) ==>
    csw_drive csw_read (csw_act fs) (MAP ctr_row code) (csm_state cst_frame cst_action st) =
      (csm_status cst_action status,csm_state cst_frame cst_action next,MAP ctr_row rest) /\
    ctr_ready fs next
Proof metis_tac[ctr_induction]
QED

(* A second receiving vat imports the exact bytes returned by the first
   one. Its action authority comes from fresh; the archived source and
   typed residual, including a refused instruction, retain their meaning. *)
Theorem ctr_delivery:
  EVERY ctr_row_ok code /\ ctr_ready fs st /\
  csw_admit 0 (MAP ctr_row code) (csm_state cst_frame cst_action st) /\
  csw_drive sdf_read sdf_retry_act code st = (status,next,rest) /\
  csw_drive sdf_read sdf_retry_act rest ((sdf_rebase fresh next) with cs_fuel := credit) =
    (out,final,left) ==>
  let native = MAP ctr_row code;
      first = csw_reply (csm_status cst_action status) (LENGTH code - LENGTH rest) native
                        (csm_state cst_frame cst_action next);
      last = csw_reply (csm_status cst_action out) (LENGTH code - LENGTH left) native
                       (csm_state cst_frame cst_action final)
  in ?packet.
    csw_wire (csw_packet fs 0 native (csm_state cst_frame cst_action st)) = first /\
    csw_resubmit fresh credit first = SOME packet /\
    csw_wire packet = last
Proof
  strip_tac >> simp[LET_THM] >>
  drule_all ctr_drive >> strip_tac >>
  `EVERY ctr_row_ok rest` by (imp_res_tac csw_residual_suffix >> gvs[]) >>
  drule ctr_rebase >> disch_then (qspecl_then [`fresh`,`credit`] strip_assume_tac) >>
  `csw_drive csw_read (csw_act fresh) (MAP ctr_row rest)
      (csm_state cst_frame cst_action next with cs_fuel := credit) =
    (csm_status cst_action out,csm_state cst_frame cst_action final,MAP ctr_row left)`
    by metis_tac[ctr_drive] >>
  `csw_wire (csw_packet fs 0 (MAP ctr_row code) (csm_state cst_frame cst_action st)) =
    csw_reply (csm_status cst_action status) (LENGTH code - LENGTH rest)
      (MAP ctr_row code) (csm_state cst_frame cst_action next)`
    by simp[csw_wire_packet,csw_run_def] >>
  `csw_admit (LENGTH code - LENGTH rest) (MAP ctr_row code) (csm_state cst_frame cst_action next)`
    by (drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`pc` |-> `0`] csw_checkpoint_preserved)) >> simp[]) >>
  `DROP (LENGTH code - LENGTH rest) code = rest`
    by metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`pc` |-> `0`] csw_absolute_pc)] >>
  simp[csw_credit_admit,csw_wire_packet,csw_run_def,GSYM MAP_DROP]
QED
