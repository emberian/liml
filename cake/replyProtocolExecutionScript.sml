Theory replyProtocolExecution
Ancestors
  replyProtocolService replyProtocolCut replyProtocolWords replyProtocolObservation
  replyProtocol dependentFrameRunLaws requestMoveExecution vatTranslation vatWire

Theorem translated_reply_fields:
  AppReturns (LIST_TYPE NUM (32::(rp_packet fs extra (rp_archive a past p flight))))
     vat_wire_v (LIST_TYPE NUM out) <=>
  rp_resume fs extra a past p flight = out
Proof simp[worker_returns_exact,vat_wire_def,rp_packet_decodes]
QED

Theorem translated_reply_words:
  AppReturns (LIST_TYPE NUM (32::input)) vat_wire_v (LIST_TYPE NUM out) <=>
    rp_wire input = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

(* Preserve the complete pending archive and live ground judgement when
   moving these source equations onto the actual translated closure. *)
Theorem translated_reply_field_wait =
  PURE_REWRITE_RULE [GSYM translated_reply_words] rp_native_wait

Theorem translated_reply_field_ground =
  PURE_REWRITE_RULE [GSYM translated_reply_words] rp_closed_ground_yield
