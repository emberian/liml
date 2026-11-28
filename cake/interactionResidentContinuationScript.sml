Theory interactionResidentContinuation
Ancestors interactionResidentAdequacy interactionResidentTranslation interactionResidentReplayWire
          interactionResidentSourceJournal interactionResidentStack interactionResidentMount
          interactionResidentParts interactionResidentWords interactionResidentCodec
          interactionResidentReplay interactionResident list arithmetic pair pred_set

(* These are precisely the two requests sent when a graph reinstalls its
   archived source and asks a receiving vat to readmit the journal. *)
Definition irac_install_def:
  irac_install c ws entry flat start <=>
    ira_call (1::entry::(iwr_code c ++ iwr_stack ws)) (1::start::iwr_code flat)
End
Definition irac_readmit_def:
  irac_readmit flat start allow tape pc <=>
    ira_call (6::start::(iwr_code flat ++
       (iwr_list (iwr_pair iwr_word iwr_msg) allow ++ iwr_list iwr_msg tape))) [1;pc]
End
Definition irac_initial_def:
  irac_initial p ws = (p,MAP (K 0n) ws)
End

Triviality irac_code_inj:
  iwr_code a = iwr_code b <=> a = b
Proof
  reverse eq_tac >- simp[] >> strip_tac >>
  `ird_code (iwr_code a) = SOME (a,[])` by metis_tac[ird_code_exact,ird_exact_def,APPEND_NIL] >>
  `ird_code (iwr_code b) = SOME (b,[])` by metis_tac[ird_code_exact,ird_exact_def,APPEND_NIL] >>
  gvs[]
QED

Triviality irac_addr_empty:
  irs_address [] (p,[]) = p
Proof simp[irs_address_def,irs_flip_def,irs_rank_via_def,irs_rank_def,irs_leaf_def]
QED
Triviality irac_addr_one:
  irs_address [w] (p,[0]) = p * LENGTH w
Proof simp[irs_address_def,irs_flip_def,irs_rank_via_def,irs_rank_def,irs_leaf_def,irs_uncons_def]
QED

Theorem irac_initial_address:
  !ws p. irs_address ws (irac_initial p ws) = rrc_entry p ws
Proof
  Induct >- simp[irac_initial_def,rrc_entry_def,irac_addr_empty] >>
  rpt gen_tac >>
  qspecl_then [`ws`,`MAP (K 0n) ws`,`[h]`,`p`,`[0n]`] mp_tac
    (Q.GENL [`ys`,`ysPCs`,`xs`,`p`,`xsPCs`] irs_address_append) >>
  simp[irac_initial_def,irac_addr_one,rrc_entry_def] >>
  fs[irac_initial_def]
QED

Theorem irac_install_exact:
  irac_install c ws entry flat start <=>
    entry < LENGTH c /\ rr_install c ws = SOME flat /\
    start = irs_address ws (irac_initial entry ws)
Proof
  simp[irac_install_def,ira_load,rrc_load_def,irac_initial_address] >>
  Cases_on `entry < LENGTH c` >> simp[] >>
  Cases_on `rr_install c ws` >> simp[irac_code_inj] >> metis_tac[]
QED

Triviality irac_final_valid:
  !ws c flat. rr_install c ws = SOME flat ==> rr_valid flat
Proof
  Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality irac_replay_sim:
  irm_implements get send good pack flat ==> rrj_sim good pack send flat
Proof
  pure_rewrite_tac[rrj_sim_def,irm_implements_def] >> metis_tac[]
QED

Triviality irac_witness:
  irac_install c ws e flat start ==>
    rr_valid flat /\ irs_fits (LENGTH c) ws (irac_initial e ws) /\ start < LENGTH flat /\
    rrj_sim (irs_fits (LENGTH c) ws) (irs_address ws) (irs_send c ws) flat
Proof
  simp[irac_install_exact] >> strip_tac >>
  `irs_fits (LENGTH c) ws (irac_initial e ws)` by
    metis_tac[irs_fresh_fits,irac_initial_def] >>
  metis_tac[irac_final_valid,irs_installed,irac_replay_sim,irm_implements_def]
QED

Triviality irac_readmit_result:
  irac_readmit flat start allow tape pc <=> rrt_audit flat start allow tape = RRTDone pc
Proof
  pure_rewrite_tac[irac_readmit_def,GSYM (CONJUNCT1 rrx_result_def),ira_audit] >> simp[]
QED

(* Admission is equivalent to an independent source execution. Decoding
   the returned native PC recovers the process and all private wire PCs.
   A custodian approves precisely the source-state/message pairs this run
   used, including their actual data, transported to the archive addresses. *)
Theorem irac_readmit_source:
  irac_install c ws e flat start ==>
  (irac_readmit flat start allow tape pc <=>
   ?s rows. rrj_trace (irs_send c ws) (irac_initial e ws) tape = SOME(s,rows) /\
      irs_fits (LENGTH c) ws s /\ irs_address ws s = pc /\
      irs_unpack ws pc = s /\ set (rrj_pack (irs_address ws) rows) SUBSET set allow)
Proof
  strip_tac >> drule irac_witness >> strip_tac >>
  `start = irs_address ws (irac_initial e ws)` by metis_tac[irac_install_exact] >>
  simp[irac_readmit_result] >>
  drule_all rrj_audit_exact >> disch_then (qspecl_then [`tape`,`pc`,`allow`] mp_tac) >>
  metis_tac[irs_recover]
QED

(* Every subsequent machine call, including a malformed message against a
   port seen before the capture, has the result of the source continuation.
   The history-sensitive decision to call step has its own inbox policy. *)
Theorem irac_resumed_step:
  irac_install c ws e flat start /\ irac_readmit flat start allow tape pc ==>
    !msg out. ira_call (3::pc::(iwr_code flat ++ iwr_msg msg)) out <=>
      ira_receipt (irs_offer c ws) (irs_send c ws) (irs_address ws) (irs_unpack ws pc) msg = out
Proof
  strip_tac >> drule irac_readmit_source >> strip_tac >>
  `rr_install c ws = SOME flat` by metis_tac[irac_install_exact] >>
  metis_tac[ira_step_source,irs_installed,irac_final_valid]
QED

(* An observer may inspect the complete worker replies, including the flat
   address, and use the accumulated bytes to choose its next typed message.
   [] refuses a message and execution can continue at the same offer. *)
Definition irac_resume_pc_def:
  irac_resume_pc (pc:num) (words:num list) = case words of 1::q::rest => q | _ => pc
End
Definition irac_action_def:
  irac_action get send pack s msg = case send s msg of NONE => ([],s) | SOME t =>
    case get t of NONE => ([],s) | SOME port => (1::pack t::iwr_port port,t)
End
Definition irac_native_future_def:
  irac_native_future flat pc seen [] = (seen,pc) /\
  irac_native_future flat pc seen (choose::more) =
    let out = rrx_wire (3::pc::(iwr_code flat ++ iwr_msg (choose seen))) in
    irac_native_future flat (irac_resume_pc pc out) (seen ++ [out]) more
End
Definition irac_source_future_def:
  irac_source_future get send pack s seen [] = (seen,s) /\
  irac_source_future get send pack s seen (choose::more) =
    let (out,t) = irac_action get send pack s (choose seen) in
    irac_source_future get send pack t (seen ++ [out]) more
End

Triviality irac_action_fst:
  FST (irac_action get send pack s m) = ira_receipt get send pack s m
Proof
  simp[irac_action_def,ira_receipt_def] >> BasicProvers.every_case_tac >> simp[]
QED

Triviality irac_correspond:
  rr_valid flat /\ irm_implements get send good pack flat /\ good s /\
  irac_action get send pack s m = (out,t) ==>
    rrx_wire (3::pack s::(iwr_code flat ++ iwr_msg m)) = out /\
    good t /\ irac_resume_pc (pack s) out = pack t
Proof
  strip_tac >>
  conj_tac
  >- (mp_tac (Q.INST [`code` |-> `flat`, `msg` |-> `m`] ira_step_source) >>
      simp[ira_call_exact,GSYM irac_action_fst]) >>
  `!t. send s m = SOME t ==> good t` by metis_tac[irm_implements_def] >>
  fs[irac_action_def] >> BasicProvers.every_case_tac >> gvs[irac_resume_pc_def]
QED

Theorem irac_experiment:
  rr_valid flat /\ irm_implements get send good pack flat ==>
  !choices s seen. good s ==>
  irac_native_future flat (pack s) seen choices =
    let (replies,t) = irac_source_future get send pack s seen choices in (replies,pack t)
Proof
  strip_tac >> Induct >- simp[irac_native_future_def,irac_source_future_def] >>
  rpt strip_tac >> Cases_on `irac_action get send pack s (h seen)` >>
  drule_all irac_correspond >> strip_tac >>
  simp[irac_native_future_def,irac_source_future_def]
QED

(* A successful receiving cut recovers the full source future. The choices
   may even depend on the different byte strings returned by earlier
   refused or admitted inputs to the restored interface. *)
Theorem irac_resumed_experiments:
  irac_install c ws e flat start /\ irac_readmit flat start allow tape pc ==>
  !choices seen. irac_native_future flat pc seen choices =
    let (replies,t) =
      irac_source_future (irs_offer c ws) (irs_send c ws) (irs_address ws)
                         (irs_unpack ws pc) seen choices
    in (replies,irs_address ws t)
Proof
  strip_tac >> drule irac_readmit_source >> strip_tac >>
  `rr_install c ws = SOME flat` by metis_tac[irac_install_exact] >>
  metis_tac[irac_experiment,irac_final_valid,irs_installed]
QED
