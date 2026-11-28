Theory dependentFrameFusionExample
Ancestors
  dependentFrameFusion dependentFrameExecution dependentFrameService dependentFrame
  dependentFlightWire dependentFlightWords dependentFrameWire dependentFrameWords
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
