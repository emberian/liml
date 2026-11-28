Theory dependentFrameFusionExample
Ancestors
  dependentFrameFusion dependentFrameExecution dependentFrameService dependentFrame
  dependentFrameBranch dependentFlightWire dependentFlightWords dependentFrameWire dependentFrameWords
  conversionSpineFusion dependentFrameKey residentCalculus vatWire requestMoveExecution
  vatTranslation list arithmetic

(* A key pair can agree on the part checked at capture and disagree on a
   remaining coordinate. No extension of the receiver's evidence, branch
   cover or seam table can change the captured key expressions. *)
Triviality dfz_refusal:
  m <= 2 /\ (ph = 1 \/ ph = 2) /\ ~df_suffix n vs l r ==>
  df_serve ph n tape m k old fresh donors seams fs vs s pre post l r w a B = [0]
Proof
  strip_tac >>
  `df_run ph n tape m k old fresh donors seams fs vs s pre post l r w a B = [0]` by
    (gvs[df_run_def,df_prepare_def,df_pending_def,LET_THM] >> rw[] >> simp[]) >>
  simp[df_serve_def]
QED

(* Opcode 29 requires an issued image for return. The two overlay commands
   parse the proposed mode before asking the captured program to run. *)
Definition dfz_answer_def:
  dfz_answer (DFXReopen fs) = 0n /\
  dfz_answer (DFXIssue fs) = 0 /\
  dfz_answer (DFXReturn a fs) = 2 /\
  dfz_answer (DFXOverlay issue m k more rows seams fs) = if m <= 2 then 0 else 2
End

Triviality dfz_terminal:
  dfx_reply [dfz_answer input] = (DFXResult [dfz_answer input],NONE)
Proof
  Cases_on `input` >> simp[dfz_answer_def,dfx_terminal_words] >>
  rw[] >> simp[dfx_terminal_words]
QED

Triviality dfz_overlay_mode:
  2 < m ==>
  df_wire_with serve (df_grow_packet m k more rows seams fs archive) = [2] /\
  df_flight_with serve (df_issue_growth_packet m k more rows seams fs archive) = [2]
Proof
  simp[df_grow_packet_def,df_issue_growth_packet_def,df_flight_with_def,
       df_wire_with_def,df_parse_grow_def]
QED

Triviality dfz_wire:
  vat_wire (28::ws) = df_wire_with df_serve ws /\
  vat_wire (29::ws) = df_flight_with df_serve ws
Proof simp[vat_wire_def]
QED

Theorem dfz_unchecked_coordinate:
  m <= 2 /\ LENGTH wit = n /\ ~df_suffix n vs l r ==>
  dfx_step (5::df_frame n wit m k old fresh donors seams vs s pre post l r w a B) input =
    (DFXResult [dfz_answer input],NONE)
Proof
  strip_tac >> rewrite_tac[GSYM dfz_terminal,dfx_step_def] >> AP_TERM_TAC >>
  Cases_on `input` >>
  simp_tac bool_ss [dfx_packet_def,listTheory.TL,dfz_answer_def]
  >- simp[dfz_wire,df_wire_reopen,dfz_refusal]
  >- simp[dfz_wire,df_flight_issue_packet,dfz_refusal]
  >- simp[dfz_wire,df_flight_return_frame] >>
  rename1 `if mode <= 2 then 0 else 2` >>
  Cases_on `b` >> Cases_on `mode <= 2` >>
  simp[dfz_wire,df_wire_grow,df_flight_issue_growth_packet,dfz_overlay_mode,
       dfz_refusal,NOT_LESS_EQUAL]
QED

(* On the region where the frozen prefix has the required length and a
   later coordinate disagrees, the saved prefix is a complete invariant
   of the protocol. The source, prior clock and branch tables can vary. *)
Theorem dfz_obstructed_fusion_iff:
  m <= 2 /\ m' <= 2 /\ LENGTH wit = n /\ LENGTH wit' = n' /\
  ~df_suffix n vs l r /\ ~df_suffix n' vs' l' r' ==>
  (csf_equivalent dfx_cut dfx_step
     (5::df_frame n wit m k old fresh ds ss vs s pre post l r w a B)
     dfx_cut dfx_step
     (5::df_frame n' wit' m' k' old' fresh' ds' ss' vs' s' pre' post' l' r' w' a' B') <=>
   n = n' /\ wit = wit')
Proof
  strip_tac >> simp[csf_equivalent_def] >> eq_tac
  >- (disch_then (qspec_then `[]` mp_tac) >> simp[csf_trace_def,dfx_archive_cut]) >>
  strip_tac >> Cases >> simp[csf_trace_def,dfx_archive_cut,dfz_unchecked_coordinate]
QED

(* The open index x_0 and constant zero agree at the zero environment.
   Their very next basis observation is one versus zero. *)
Definition dfz_image_def:
  dfz_image w =
    5 :: df_frame 1 [0] 0 0 [] [] [] [] [0] F [] [] (RVar 0) (RLit 0) w 0 RNat
End

Definition dfz_capture_def:
  dfz_capture w =
    28 :: df_capture_packet 1 0 0 [] [] [] [] [] [0] F [] [] (RVar 0) (RLit 0) w 0 RNat
End

Triviality dfz_key_failure:
  ~df_suffix 1 [0] (RVar 0) (RLit 0)
Proof EVAL_TAC
QED

Triviality dfz_key_capture:
  df_run 0 1 [] 0 0 [] [] [] [] [] [0] F [] [] (RVar 0) (RLit 0) w 0 RNat = [5;0]
Proof EVAL_TAC
QED

Theorem dfz_reachable:
  AppReturns (LIST_TYPE NUM (dfz_capture w)) vat_wire_v (LIST_TYPE NUM (dfz_image w))
Proof
  simp[dfz_capture_def,dfz_image_def,translated_df_capture,df_serve_def,dfz_key_capture]
QED

Theorem dfz_image_injective:
  dfz_image w = dfz_image v <=> w = v
Proof
  simp[dfz_image_def] >> eq_tac >> strip_tac >> gvs[] >>
  pop_assum (mp_tac o AP_TERM ``df_parse_frame``) >> simp[]
QED

Theorem dfz_protocol_fusion:
  csf_equivalent dfx_cut dfx_step (dfz_image w) dfx_cut dfx_step (dfz_image v)
Proof
  simp[csf_equivalent_def] >> Cases >>
  simp[csf_trace_def,dfz_image_def,dfx_archive_cut,dfz_unchecked_coordinate,dfz_key_failure]
QED

Theorem dfz_raw_fusion:
  csf_equivalent I dfx_step (dfz_image w) I dfx_step (dfz_image v) <=> w = v
Proof simp[dfx_full_image_fusion,dfz_image_injective]
QED

(* A cover-mode image retains a selector for the other modes.  Checking
   its entire cover never selects a single case by that number. *)
Triviality dfz_cover_reopen:
  df_serve 1 n wit 0 i old fresh ds ss fs vs s pre post l r w a B =
  df_serve 1 n wit 0 j old fresh ds ss fs vs s pre post l r w a B
Proof
  simp[df_service_resume,df_run_def,df_prepare_def,df_required_def,df_tape_ok_def,
       df_rows_def,df_lookup_def,df_select_def,df_emit_def,LET_THM]
QED

Triviality dfz_cover_issuance:
  df_serve 2 n wit 0 i old fresh ds ss fs vs s pre post l r w a B = [0]
Proof simp[df_serve_def,df_run_def,df_prepare_def,df_pending_def,LET_THM]
QED

Theorem dfz_cover_coalesces:
  LENGTH wit = n ==>
  dfx_step (5::df_frame n wit 0 i old fresh ds ss vs s pre post l r w a B) input =
  dfx_step (5::df_frame n wit 0 j old fresh ds ss vs s pre post l r w a B) input
Proof
  strip_tac >> Cases_on `input` >>
  simp_tac bool_ss [dfx_step_def,dfx_packet_def,listTheory.TL]
  >- (AP_TERM_TAC >> simp[dfz_wire,df_wire_reopen] >> MATCH_ACCEPT_TAC dfz_cover_reopen)
  >- simp[dfz_wire,df_flight_issue_packet,dfz_cover_issuance]
  >- simp[dfz_wire,df_flight_return_frame]
  >> Cases_on `b` >> Cases_on `n' <= 2` >>
  simp[dfz_wire,df_wire_grow,df_flight_issue_growth_packet,dfz_overlay_mode,NOT_LESS_EQUAL]
QED

Theorem dfz_cover_fusion:
  LENGTH wit = n ==>
  csf_equivalent dfx_cut dfx_step (5::df_frame n wit 0 i old fresh ds ss vs s pre post l r w a B)
                 dfx_cut dfx_step (5::df_frame n wit 0 j old fresh ds ss vs s pre post l r w a B)
Proof
  strip_tac >> simp[csf_equivalent_def] >> Cases >> simp[csf_trace_def,dfx_archive_cut] >>
  metis_tac[dfz_cover_coalesces]
QED

Definition dfz_cover_image_def:
  dfz_cover_image i = 5 :: df_frame 1 [0] 0 i [] [] [] [] [] F [] [] (RLit 0) (RLit 0) 0 0 RNat
End

Theorem dfz_cover_captured:
  AppReturns (LIST_TYPE NUM (28 :: df_capture_packet 1 0 i [] [] [] [] [] [] F [] []
                  (RLit 0) (RLit 0) 0 0 RNat)) vat_wire_v (LIST_TYPE NUM (dfz_cover_image i))
Proof
  `df_run 0 1 [] 0 i [] [] [] [] [] [] F [] [] (RLit 0) (RLit 0) 0 0 RNat = [5;0]`
      by EVAL_TAC >>
  simp[translated_df_capture,df_serve_def,dfz_cover_image_def]
QED

Theorem dfz_cover_productive:
  dfx_step (dfz_cover_image i) (DFXReopen []) = (DFXResult [1],NONE)
Proof
  `df_run 1 1 [0] 0 i [] [] [] [] [] [] F [] [] (RLit 0) (RLit 0) 0 0 RNat = [1]` by EVAL_TAC >>
  simp[dfz_cover_image_def,dfx_packet_def,dfx_step_def,dfz_wire,
       df_wire_reopen,df_service_resume,dfx_terminal_words]
QED

Theorem dfz_cover_observers:
  csf_equivalent dfx_cut dfx_step (dfz_cover_image i) dfx_cut dfx_step (dfz_cover_image j) /\
  (csf_equivalent I dfx_step (dfz_cover_image i) I dfx_step (dfz_cover_image j) <=> i = j)
Proof
  simp[dfx_full_image_fusion,dfz_cover_image_def,dfz_cover_fusion] >>
  eq_tac >> strip_tac >> gvs[] >>
  pop_assum (mp_tac o AP_TERM ``df_parse_frame``) >> simp[]
QED

(* Birth 23 has one new route carrying a swap.  Its resident callback
   reads slot two of the return environment, the transported clock. *)
Definition dfz_cover_sent_def:
  dfz_cover_sent = 7 :: df_frame 1 [0;0;0;1;3;0;1] 2 23 [] [23] [(23,[T],RVar 2)] []
                            [] F [] [] (RLit 0) (RLit 0) 0 0 RNat
End

Theorem dfz_cover_grow_and_issue:
  dfx_step (dfz_cover_image i)
      (DFXOverlay T 2 23 [23] [(23,[T],RVar 2)] [] [(0,0,0);(1,0,1)]) =
    (DFXArchive 7 1 [0;0;0;1;3;0;1],SOME dfz_cover_sent)
Proof
  `df_run 2 1 [0] 2 23 [] [23] [(23,[T],RVar 2)] [] [(0,0,0);(1,0,1)]
     [] F [] [] (RLit 0) (RLit 0) 0 0 RNat = [7;0;0;1;3;0;1]` by EVAL_TAC >>
  simp[dfz_cover_image_def,dfz_cover_sent_def,dfx_step_def,dfx_packet_def,dfz_wire,
       df_flight_issue_growth_packet,df_serve_def,dfx_reply_def,dfx_archive_cut]
QED

Theorem dfz_cover_return_clock:
  dfx_step dfz_cover_sent (DFXReturn 9 [(0,0,0);(1,0,1);(2,0,8);(3,0,9)]) =
    (DFXResult [1;0;0;1;3;0;1;8;9;3],NONE)
Proof
  `df_run 3 1 [0;0;0;1;3;0;1] 2 23 [] [23] [(23,[T],RVar 2)] [] [(0,0,0);(1,0,1);(2,0,8);(3,0,9)]
     [] F [] [] (RLit 0) (RLit 0) 0 9 RNat = [1;0;0;1;3;0;1;8;9;3]` by EVAL_TAC >>
  simp[dfz_cover_sent_def,dfx_return_at_cut,dfx_terminal_words]
QED

(* The two capture histories have the same visible prefix. Asking once on
   the empty current cut exposes the withheld coordinate: one rejects and
   the cover with the constant key completes. *)
Theorem dfz_one_reopen_separates:
  dfx_cut (dfz_image w) = dfx_cut (dfz_cover_image i) /\
  ~csf_equivalent dfx_cut dfx_step (dfz_image w) dfx_cut dfx_step (dfz_cover_image i)
Proof
  conj_tac >- simp[dfz_image_def,dfz_cover_image_def,dfx_archive_cut] >>
  simp[csf_equivalent_def] >> qexists_tac `[DFXReopen []]` >>
  simp[csf_trace_def,dfz_cover_productive,dfz_image_def,dfx_archive_cut,
       dfz_unchecked_coordinate,dfz_answer_def,dfz_key_failure]
QED
