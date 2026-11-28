Theory replyProtocolRecutExecution
Ancestors replyProtocolPinned replyProtocolExecution

(* The conclusion concerns the exported dispatcher's application to opcode
   32. The observed clock comes from a successful historical return; the
   receiver supplies arbitrary current facts and further reply fields. *)
Theorem translated_reply_recut =
  PURE_REWRITE_RULE [GSYM translated_reply_words] rpr_pinned_wire
