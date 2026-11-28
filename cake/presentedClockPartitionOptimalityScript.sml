Theory presentedClockPartitionOptimality
Ancestors presentedClockPartitionExecution presentedClockPartitionWordsComplete

(* The shortest successful invocation uses one proof row per occurrence
   outside the class minima. Every accepted array has such a certificate. *)
Theorem pcp_native_certifiable =
  REWRITE_RULE [GSYM pcp_native_packet_accept] pcp_words_partition_complete

Theorem pcp_native_minimum =
  REWRITE_RULE [GSYM pcp_native_packet_accept] pcp_words_minimum
