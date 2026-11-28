Theory holeFutureExecution
Ancestors holeFutureWire holeFutureWords holeFutureCertificate holeFutureUniform
          holeDonation requestMoveExecution vatTranslation vatWire list pred_set

(* One translated entry point serves both claims. A caller supplying bytes
   from another vat receives a judgment against the cut in this invocation. *)
Theorem translated_hfw_words:
  AppReturns (LIST_TYPE NUM (37::payload)) vat_wire_v (LIST_TYPE NUM out) <=>
    hfw_wire payload = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem translated_hfw_packet =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_packet_decodes

Theorem translated_hfw_negative =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_negative_packet

Theorem translated_hfw_positive =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_positive_packet

Theorem translated_hfw_wire_exact =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_wire_exact

Theorem translated_hfw_uniform_future =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_uniform_future

Theorem translated_hfw_negative_evidence =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_negative_evidence
