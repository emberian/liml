Theory fieldCheckpointMergeExample
Ancestors
  fieldCheckpointReach fieldCheckpointDescent fieldCheckpointImage fieldHandoffExample fieldRegraftService fieldRegraftWords
  replyProtocolService dependentCoordinateProgram dependentFrame
  dependentFrameWire dependentFrameWords dependentFrameWarrant requestTransport residentCalculus
  requestMoveExecution vatWire vatTranslation list

(* The callback reads its actual clock from its reply telescope. Idle ticks
   leave authority and tickets unchanged, while changing the recorded clock. *)
Definition fcm_flight_def:
  fcm_flight route =
    let row = (route,RVar 2); key = RLit 13 in
      df_frame 1 (13 :: df_offer [] F [] [] key 100 row)
        1 0 [(0,row)] [] [] [] [] F [] [] key key 100 0 RNat
End

Definition fcm_base_def:
  fcm_base = [(0n,13n,100n);(2,13,200)]
End

Definition fcm_cut_def:
  fcm_cut z = (4,8,z)::fcm_base
End

Definition fcm_receipt_def:
  fcm_receipt (c:num) = [1;13;0;0;c;100;100;200;200;c]
End

Definition fcm_archive_def:
  fcm_archive = rp_archive 200 [4] fh_receiver (fcm_flight [F;F])
End

Definition fcm_open_def:
  fcm_open = 8 :: (fcm_receipt 4 ++ [1;4;8] ++ fcm_archive)
End

(* The transport reads the new clock at position 4 of the target receipt.
   Its two source checkpoints differ both in archived field and clock. *)
Definition fcm_packet_def:
  fcm_packet route oldField z =
    frg_packet fcm_base (fcm_cut z) (DCPField 2 4)
      200 [oldField] fh_receiver (fcm_flight route) 200 fh_receiver (fcm_flight [F;F])
End

Theorem fcm_old_waits:
  rp_wire (rp_packet fcm_base [] (rp_archive 200 [5] fh_receiver (fcm_flight []))) =
    8 :: (fcm_receipt 1 ++ [1;1;6] ++ rp_archive 200 [5] fh_receiver (fcm_flight [])) /\
  rp_wire (rp_packet fcm_base [] (rp_archive 200 [9] fh_receiver (fcm_flight [F]))) =
    8 :: (fcm_receipt 2 ++ [1;2;11] ++ rp_archive 200 [9] fh_receiver (fcm_flight [F])) /\
  rp_archive 200 [5] fh_receiver (fcm_flight []) <> rp_archive 200 [9] fh_receiver (fcm_flight [F])
Proof EVAL_TAC
QED

Theorem fcm_worker_regraft[local]:
  AppReturns (LIST_TYPE NUM (36::ws)) vat_wire_v (LIST_TYPE NUM out) <=> frg_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem fcm_worker_fields[local]:
  AppReturns (LIST_TYPE NUM (32::ws)) vat_wire_v (LIST_TYPE NUM out) <=> rp_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem fcm_regraft_both:
  AppReturns (LIST_TYPE NUM (36 :: fcm_packet [] 5 41)) vat_wire_v
    (LIST_TYPE NUM (frg_success [4] fcm_open)) /\
  AppReturns (LIST_TYPE NUM (36 :: fcm_packet [F] 9 73)) vat_wire_v
    (LIST_TYPE NUM (frg_success [4] fcm_open))
Proof simp[fcm_worker_regraft] >> EVAL_TAC
QED

Theorem fcm_open_each:
  rp_wire (rp_packet (fcm_cut z) [] fcm_archive) = fcm_open
Proof
  simp[rp_packet_decodes,rp_resume_def,fcm_archive_def,fcm_flight_def,LET_THM] >> EVAL_TAC
QED

Theorem fcm_reply_exact:
  rp_wire (rp_packet (fcm_cut z) [w] fcm_archive) =
    if w = z then 9 :: (fcm_receipt 4 ++ [1;4;8;w]) else df_facts_report [(4,8,w)]
Proof
  simp[rp_packet_decodes,rp_resume_def,fcm_archive_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> Cases_on `w = z` >> gvs[] >> EVAL_TAC
QED
(* The exported closure can yield a typed value at this checkpoint exactly
   for the witness named by the receiving cut. The remaining response words
   are existential so no agreement between receipts is assumed. *)
Theorem fcm_worker_yield_iff:
  (?rest. AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut z) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::rest))) <=> w = z
Proof
  Cases_on `w = z` >> simp[fcm_worker_fields,fcm_reply_exact,df_facts_report_def]
QED

Theorem fcm_joint_worker_witness:
  (?w r s.
     AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut x) [w] fcm_archive))
       vat_wire_v (LIST_TYPE NUM (9::r)) /\
     AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut y) [w] fcm_archive))
       vat_wire_v (LIST_TYPE NUM (9::s))) <=> x = y
Proof metis_tac[fcm_worker_yield_iff]
QED

Theorem fcm_two_cut_obstruction:
  AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut 41) [41] fcm_archive))
    vat_wire_v (LIST_TYPE NUM (9 :: (fcm_receipt 4 ++ [1;4;8;41]))) /\
  AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut 73) [73] fcm_archive))
    vat_wire_v (LIST_TYPE NUM (9 :: (fcm_receipt 4 ++ [1;4;8;73]))) /\
  ~?w r s. AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut 41) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::r)) /\
           AppReturns (LIST_TYPE NUM (32::rp_packet (fcm_cut 73) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::s))
Proof
  conj_tac >- simp[fcm_worker_fields,fcm_reply_exact] >>
  conj_tac >- simp[fcm_worker_fields,fcm_reply_exact] >>
  mp_tac (Q.INST [`x` |-> `41n`,`y` |-> `73n`] fcm_joint_worker_witness) >> simp[]
QED


Definition fcm_historical_def:
  fcm_historical route field =
    rp_wire (rp_packet fcm_base [] (rp_archive 200 [field] fh_receiver (fcm_flight route)))
End

Theorem fcm_edges:
  fcp_edge (fcm_packet [] 5 41) (fcm_historical [] 5) [4] fcm_open fcm_archive (fcm_cut 41) /\
  fcp_edge (fcm_packet [F] 9 73) (fcm_historical [F] 9) [4] fcm_open fcm_archive (fcm_cut 73)
Proof
  `frg_issued (fcm_flight []) /\ frg_issued (fcm_flight [F]) /\ frg_issued (fcm_flight [F;F])`
    by EVAL_TAC >>
  mp_tac (REWRITE_RULE [fcm_worker_regraft] fcm_regraft_both) >>
  simp[fcp_edge_def,fcm_packet_def,frg_packet_roundtrip,fcm_historical_def,
       fcm_archive_def,fcm_open_def] >> metis_tac[]
QED

Theorem fcm_advance_iff:
  fcp_advance (fcm_cut z) fcm_archive w <=> w = z
Proof Cases_on `w = z` >> simp[fcp_advance_def,fcm_reply_exact,df_facts_report_def]
QED

Theorem fcm_can_both:
  (fcp_can (fcm_packet [] 5 41) w <=> w = 41) /\
  (fcp_can (fcm_packet [F] 9 73) w <=> w = 73)
Proof metis_tac[fcp_can_exact,fcm_edges,fcm_advance_iff]
QED

(* Every successful witness in this family carries clock word 4, even though
   the actual returned fields can differ and no single witness serves both. *)
Theorem fcm_yield_clock:
  EL 5 (rp_wire (rp_packet (fcm_cut z) [z] fcm_archive)) = 4
Proof simp[fcm_reply_exact,fcm_receipt_def] >> EVAL_TAC
QED

Theorem fcm_accepted_reply_clock:
  fcp_advance (fcm_cut z) fcm_archive w ==>
  EL 5 (rp_wire (rp_packet (fcm_cut z) [w] fcm_archive)) = 4
Proof simp[fcm_advance_iff] >> metis_tac[fcm_yield_clock]
QED

(* Even the entire new checkpoint is too coarse to choose a uniform reply.
   Each source represented by that checkpoint still has an admitted next step. *)
Theorem fcm_open_without_common:
  let roster = (λr. r = fcm_packet [] 5 41 \/ r = fcm_packet [F] 9 73);
      see = (λ(old:num list) (fields:num list) (out:num list). out)
  in fci_positive (fcp_slice roster see) (λr. ?w. fcp_can r w) fcm_open /\
     ~?w. fcp_common roster see fcm_open w
Proof
  simp_tac bool_ss [LET_THM] >>
  mp_tac (Q.INST
    [`x` |-> `fcm_packet [] 5 41`, `y` |-> `fcm_packet [F] 9 73`,
     `a` |-> `fcm_historical [] 5`, `b` |-> `fcm_historical [F] 9`,
     `i` |-> `[4n]`, `j` |-> `[4n]`, `c` |-> `fcm_open`, `d` |-> `fcm_open`,
     `k` |-> `fcm_archive`, `l` |-> `fcm_archive`,
     `fs` |-> `fcm_cut 41`, `gs` |-> `fcm_cut 73`,
     `see` |-> `λ(x:num list) (i:num list) (c:num list). c`, `v` |-> `fcm_open`]
    (INST_TYPE [alpha |-> ``:num list``] fcp_local_without_common)) >>
  simp[fcm_edges,fcm_advance_iff]
QED

(* Looking at every byte of the new packet still cannot tell which clock
   the original callback read. This predicate distinguishes the old packets
   themselves, independently of how the receiving custodian represents facts. *)
Theorem fcm_clock_has_no_descent:
  roster (fcm_packet [] 5 41) /\ roster (fcm_packet [F] 9 73) ==>
  ~?Q. fci_descends (fcp_projects roster) (\old. EL 5 old = 1) Q
Proof
  strip_tac >>
  `EL 5 (fcm_historical [] 5) = 1 /\ EL 5 (fcm_historical [F] 9) = 2`
    by (simp[fcm_historical_def,fcm_old_waits,fcm_receipt_def] >> EVAL_TAC) >>
  simp[fci_descends_def] >> metis_tac[fcp_projects_def,fcm_edges,DECIDE ``1n <> 2``]
QED
