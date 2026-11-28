Theory dependentFrameFusion
Ancestors
  conversionSpineFusion dependentFrameWire dependentFrameWords dependentFlightWords
  dependentFrameService dependentFlightWire dependentFrame requestMoveExecution
  vatTranslation vatWire conversionSourceFrame residentCalculus list pair option

(* The five inputs available after capture carry the receiver's current cut.
   Both kinds of overlay reuse the ordinary growth packet. Each operation
   consumes the image body after its outer capture or issue tag. *)
Datatype:
  dfx_input =
    DFXReopen ((num # num # num) list)
  | DFXIssue ((num # num # num) list)
  | DFXReturn num ((num # num # num) list)
  | DFXOverlay bool num num (num list) ((num # bool list # rc_term) list)
               ((num # num) list) ((num # num # num) list)
End

Definition dfx_packet_def:
  dfx_packet (DFXReopen fs) saved_image = 28 :: df_reopen_packet fs (TL saved_image) /\
  dfx_packet (DFXIssue fs) saved_image = 29 :: df_issue_packet fs (TL saved_image) /\
  dfx_packet (DFXReturn a fs) saved_image = 29 :: df_return_packet a fs (TL saved_image) /\
  dfx_packet (DFXOverlay issue m k more rows seams fs) saved_image =
    if issue then 29 :: df_issue_growth_packet m k more rows seams fs (TL saved_image)
    else 28 :: df_grow_packet m k more rows seams fs (TL saved_image)
End

(* A protocol observer may inspect the phase, number of checked coordinates
   and their evidence. At issue the evidence also contains the six-word offer.
   Keep the complete private archive for the next packet. A non-image result
   exports every word, including unmet demands, seam conflicts and receipts. *)
Datatype:
  dfx_view = DFXArchive num num (num list) | DFXResult (num list)
End

Definition dfx_cut_def:
  dfx_cut [] = DFXResult [] /\
  dfx_cut (tag::body) =
    if tag = 5 \/ tag = 7 then
      case df_parse_frame body of NONE => DFXResult (tag::body)
      | SOME frame => DFXArchive tag (FST frame) (FST (SND frame))
    else DFXResult (tag::body)
End

Definition dfx_reply_def:
  dfx_reply words =
    (dfx_cut words, case dfx_cut words of
       DFXArchive _ _ _ => SOME words | DFXResult _ => NONE)
End

Definition dfx_continues_def:
  dfx_continues (DFXArchive mark n tape) = T /\ dfx_continues (DFXResult words) = F
End

Triviality dfx_reply_shape:
  FST (dfx_reply words) = dfx_cut words /\
  (IS_SOME (SND (dfx_reply words)) <=> dfx_continues (dfx_cut words))
Proof Cases_on `dfx_cut words` >> simp[dfx_reply_def,dfx_continues_def]
QED

Definition dfx_step_def:
  dfx_step saved_image input = dfx_reply (vat_wire (dfx_packet input saved_image))
End

Theorem dfx_archive_cut:
  m <= 2 /\ (mark = 5 \/ mark = 7) ==>
  dfx_cut (mark :: df_frame n wit m k old fresh donors seams vs s pre post l r w a B) =
    DFXArchive mark n wit
Proof simp[dfx_cut_def]
QED

Theorem dfx_archive_successor:
  m <= 2 /\ (mark = 5 \/ mark = 7) /\
  saved_image = mark :: df_frame n wit m k old fresh donors seams vs s pre post l r w a B ==>
  dfx_reply saved_image = (DFXArchive mark n wit,SOME saved_image)
Proof rw[dfx_reply_def] >> simp[dfx_archive_cut]
QED

Theorem dfx_issue_witness:
  m <= 2 ==>
  dfx_cut (7 :: df_frame n (prefix ++ [key;src;dst;clock;w0;w1]) m k old fresh donors seams
                 vs s pre post l r w 0 B) =
    DFXArchive 7 n (prefix ++ [key;src;dst;clock;w0;w1])
Proof simp[dfx_archive_cut]
QED

Theorem dfx_terminal_words:
  tag <> 5 /\ tag <> 7 ==>
  dfx_reply (tag::words) = (DFXResult (tag::words),NONE)
Proof simp[dfx_cut_def,dfx_reply_def]
QED

(* The source phase guard can branch on the prefix at capture and the
   newly dispatched offer at issue. Both are projections of the portable cut. *)
Definition dfx_fields_def:
  dfx_fields (DFXResult words) = words /\
  dfx_fields (DFXArchive mark n tape) = mark :: (if mark = 7 then DROP n tape else tape)
End

Theorem dfx_source_fields:
  dfx_fields (DFXArchive 5 n tape) = sdf_words (SDFCaptured n tape) /\
  dfx_fields (DFXArchive 7 n tape) = sdf_words (SDFIssued n tape) /\
  dfx_fields (DFXResult out) = sdf_words (SDFTerminal out)
Proof simp[dfx_fields_def,sdf_words_def]
QED

Theorem dfx_actual_step:
  dfx_step saved_image input = (event,next) <=>
  ?words. AppReturns (LIST_TYPE NUM (dfx_packet input saved_image)) vat_wire_v (LIST_TYPE NUM words) /\
          dfx_reply words = (event,next)
Proof simp[worker_returns_exact,dfx_step_def]
QED

Theorem dfx_issue_at_cut:
  m <= 2 /\ df_run 2 n wit m k old fresh donors seams fs vs s pre post l r w a B = 7::offer ==>
  dfx_step (5::df_frame n wit m k old fresh donors seams vs s pre post l r w a B) (DFXIssue fs) =
    (DFXArchive 7 n (wit ++ offer),
     SOME (7::df_frame n (wit ++ offer) m k old fresh donors seams vs s pre post l r w 0 B))
Proof
  strip_tac >>
  drule df_service_issue >> strip_tac >>
  simp_tac bool_ss [dfx_step_def,dfx_packet_def,listTheory.TL] >>
  simp[vat_wire_def,df_flight_issue_packet] >> simp[dfx_reply_def,dfx_archive_cut]
QED

Theorem dfx_return_at_cut:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  dfx_step (7::df_frame n wit m k old fresh donors seams vs s pre post l r w 0 B)
    (DFXReturn actual fs) =
  dfx_reply (df_run 3 n wit m k old fresh donors seams fs vs s pre post l r w actual B)
Proof
  strip_tac >> simp_tac bool_ss [dfx_step_def,dfx_packet_def,listTheory.TL] >>
  simp[vat_wire_def,df_flight_return_packet,df_service_resume]
QED

(* The local criterion quantifies over actual returns at the two live images.
   A further liveness test is redundant: the event constructor already says
   whether those returned words are a portable continuation. A client can
   always start another experiment from an earlier immutable archive. *)
Theorem dfx_fusion:
  csf_equivalent dfx_cut dfx_step a dfx_cut dfx_step b <=>
  !x y. csf_reached dfx_step a dfx_step b x y ==>
    dfx_cut x = dfx_cut y /\ !input left right.
      AppReturns (LIST_TYPE NUM (dfx_packet input x)) vat_wire_v (LIST_TYPE NUM left) /\
      AppReturns (LIST_TYPE NUM (dfx_packet input y)) vat_wire_v (LIST_TYPE NUM right) ==>
      dfx_cut left = dfx_cut right
Proof
  simp[csf_exact,csf_local_def,worker_returns_exact,dfx_step_def,dfx_reply_shape] >>
  metis_tac[]
QED

Theorem dfx_divergent_cut:
  csf_reached dfx_step a dfx_step b x y /\ dfx_cut x <> dfx_cut y ==>
  ~csf_equivalent dfx_cut dfx_step a dfx_cut dfx_step b
Proof metis_tac[dfx_fusion]
QED

(* Equal completion tags do not erase a changed return value, transported
   warrant or clock. The same argument separates two distinct blockers. *)
Theorem dfx_divergent_result:
  csf_reached dfx_step a dfx_step b x y /\ tag <> 5 /\ tag <> 7 /\ left <> right /\
  AppReturns (LIST_TYPE NUM (dfx_packet input x)) vat_wire_v (LIST_TYPE NUM (tag::left)) /\
  AppReturns (LIST_TYPE NUM (dfx_packet input y)) vat_wire_v (LIST_TYPE NUM (tag::right)) ==>
  ~csf_equivalent dfx_cut dfx_step a dfx_cut dfx_step b
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `csf_equivalent _ _ _ _ _ _` (fn eqth =>
    qpat_x_assum `csf_reached _ _ _ _ _ _` (fn reach =>
      mp_tac (Q.SPECL [`input`,`tag::left`,`tag::right`]
        (CONJUNCT2 (MATCH_MP (Q.SPECL [`x`,`y`] (MATCH_MP (iffLR dfx_fusion) eqth)) reach))))) >>
  simp[dfx_cut_def]
QED

(* A client can also inspect the entire archive. Such a client can see an
   edit to private continuation code before the first call. *)
Theorem dfx_full_image_fusion:
  csf_equivalent I dfx_step a I dfx_step b <=> a = b
Proof
  simp[csf_equivalent_def] >> eq_tac
  >- (disch_then (qspec_then `[]` mp_tac) >> simp[csf_trace_def]) >>
  simp[]
QED
